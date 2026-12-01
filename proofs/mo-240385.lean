import OMAStatements.S_mo_240385

/-!
The bar maps apply the given morphism to the leftmost tensor factor.
Homogeneous projections split the total grading.
Appending an identity contracts the augmented complex at each object.
-/

namespace OMA.BarProof

open S_mo_240385
open scoped TensorProduct

noncomputable section

variable {k : Type} [CommRing k] {A : DgCat k}

local instance objDec : DecidableEq A.Obj := Classical.decEq _

private abbrev L (M : RightDgMod k A) (p : ℕ) (Y : A.Obj) :=
  (BarLeftMod k A M p Y).carrier

private abbrev B := BarResCarrier k A
private abbrev PL := barLeftParity k A
private abbrev DL := barLeftDInt k A
private abbrev μ := barLeftMu k A
private abbrev DI := barDInt k A
private abbrev DB := barDBar k A
private abbrev D := barD k A
private abbrev ε := barAug k A
private abbrev F {M N : RightDgMod k A}
    (f : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier) := barMap k A f
private abbrev FL {M N : RightDgMod k A}
    (f : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier) := barLeftMap k A f
private abbrev LG := barLeftGrade k A
private abbrev G := barGrade k A

variable {M N P : RightDgMod k A}

private abbrev Factors (M : RightDgMod k A) (p : ℕ) (Y : A.Obj) (Z : A.Obj) :=
  L M p Z ⊗[k] (A.Hom Y Z).carrier

private def j {p : ℕ} {Y Z : A.Obj} :
    L M p Z →ₗ[k] (A.Hom Y Z).carrier →ₗ[k] L M (p + 1) Y :=
  TensorProduct.curry (DirectSum.lof k A.Obj (Factors M p Y) Z)

private def b {p : ℕ} {X Y : A.Obj} :
    L M p Y →ₗ[k] (A.Hom X Y).carrier →ₗ[k] B M X :=
  TensorProduct.curry
    ((DirectSum.lof k ℕ (fun q => BarCol k A M q X) p).comp
      (DirectSum.lof k A.Obj (Factors M p X) Y))

private theorem ten_ext {U V W : Type} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {f g : U ⊗[k] V →ₗ[k] W} (h : ∀ x y, f (x ⊗ₜ y) = g (x ⊗ₜ y)) :
    f = g := TensorProduct.ext' h

private theorem j_ext {p : ℕ} {Y : A.Obj} {W : Type} [AddCommGroup W] [Module k W]
    {f g : L M (p + 1) Y →ₗ[k] W}
    (h : ∀ Z (u : L M p Z) (a : (A.Hom Y Z).carrier), f (j u a) = g (j u a)) :
    f = g := by
  apply DirectSum.linearMap_ext
  intro Z
  exact ten_ext (h Z)

private theorem b_ext {X : A.Obj} {W : Type} [AddCommGroup W] [Module k W]
    {f g : B M X →ₗ[k] W}
    (h : ∀ p Y (u : L M p Y) (a : (A.Hom X Y).carrier), f (b u a) = g (b u a)) :
    f = g := by
  apply DirectSum.linearMap_ext
  intro p
  apply DirectSum.linearMap_ext
  intro Y
  exact ten_ext (h p Y)

private theorem j_apply {p : ℕ} {Y Z : A.Obj} (u : L M p Z)
    (a : (A.Hom Y Z).carrier) :
    j u a = DirectSum.lof k A.Obj (Factors M p Y) Z (u ⊗ₜ a) := rfl

private theorem b_apply {p : ℕ} {X Y : A.Obj} (u : L M p Y)
    (a : (A.Hom X Y).carrier) :
    b u a = DirectSum.lof k ℕ (fun q => BarCol k A M q X) p
      (DirectSum.lof k A.Obj (Factors M p X) Y (u ⊗ₜ a)) := rfl

private theorem eq_on_j {p : ℕ} {Y : A.Obj} {W : Type} [AddCommGroup W] [Module k W]
    (f g : L M (p + 1) Y →ₗ[k] W)
    (h : ∀ Z (u : L M p Z) (a : (A.Hom Y Z).carrier), f (j u a) = g (j u a))
    (x : L M (p + 1) Y) : f x = g x := DFunLike.congr_fun (j_ext h) x

@[local simp] private theorem j_add (p : ℕ) (Y Z : A.Obj) (u v : L M p Z)
    (a : (A.Hom Y Z).carrier) : j (u + v) a = j u a + j v a := by simp [map_add]
@[local simp] private theorem j_sub (p : ℕ) (Y Z : A.Obj) (u v : L M p Z)
    (a : (A.Hom Y Z).carrier) : j (u - v) a = j u a - j v a := by simp [map_sub]
@[local simp] private theorem j_neg (p : ℕ) (Y Z : A.Obj) (u : L M p Z)
    (a : (A.Hom Y Z).carrier) : j (-u) a = -j u a := by simp [map_neg]
@[local simp] private theorem j_zero (p : ℕ) (Y Z : A.Obj)
    (a : (A.Hom Y Z).carrier) : j (M := M) (p := p) 0 a = 0 := by simp
@[local simp] private theorem j_zsmul (p : ℕ) (Y Z : A.Obj) (c : ℤ) (u : L M p Z)
    (a : (A.Hom Y Z).carrier) : j (c • u) a = c • j u a := by simp
@[local simp] private theorem j_smul (p : ℕ) (Y Z : A.Obj) (c : k) (u : L M p Z)
    (a : (A.Hom Y Z).carrier) : j (c • u) a = c • j u a := by simp

@[local simp] private theorem b_add (p : ℕ) (X Y : A.Obj) (u v : L M p Y)
    (a : (A.Hom X Y).carrier) : b (u + v) a = b u a + b v a := by simp [map_add]
@[local simp] private theorem b_sub (p : ℕ) (X Y : A.Obj) (u v : L M p Y)
    (a : (A.Hom X Y).carrier) : b (u - v) a = b u a - b v a := by simp [map_sub]
@[local simp] private theorem b_neg (p : ℕ) (X Y : A.Obj) (u : L M p Y)
    (a : (A.Hom X Y).carrier) : b (-u) a = -b u a := by simp [map_neg]
@[local simp] private theorem b_zero (p : ℕ) (X Y : A.Obj)
    (a : (A.Hom X Y).carrier) : b (M := M) (p := p) 0 a = 0 := by simp
@[local simp] private theorem b_zsmul (p : ℕ) (X Y : A.Obj) (c : ℤ) (u : L M p Y)
    (a : (A.Hom X Y).carrier) : b (c • u) a = c • b u a := by simp
@[local simp] private theorem b_smul (p : ℕ) (X Y : A.Obj) (c : k) (u : L M p Y)
    (a : (A.Hom X Y).carrier) : b (c • u) a = c • b u a := by simp

@[local simp] private theorem contractPair_tmul
    {U V W R Z : Type} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup R] [Module k R]
    [AddCommGroup Z] [Module k Z] (l : U →ₗ[k] U) (m : V →ₗ[k] W →ₗ[k] R)
    (f : U ⊗[k] R →ₗ[k] Z) (u : U) (v : V) (w : W) :
    contractPair l m f ((u ⊗ₜ v) ⊗ₜ w) = f (l u ⊗ₜ m v w) := by
  simp [contractPair]

@[local simp] private theorem directSumTensorLift_tmul
    {ι : Type} [DecidableEq ι] (U : ι → Type)
    [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
    {W Z : Type} [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]
    (f : ∀ i, U i ⊗[k] W →ₗ[k] Z) (i : ι) (u : U i) (w : W) :
    directSumTensorLift U f (DirectSum.lof k ι U i u ⊗ₜ w) = f i (u ⊗ₜ w) := by
  simp [directSumTensorLift]

private theorem pl_j {p : ℕ} {Y Z : A.Obj} (u : L M p Z) (a : (A.Hom Y Z).carrier) :
    PL M (p + 1) Y (j u a) = -j (PL M p Z u) ((A.Hom Y Z).parity a) := by
  simp only [PL, j_apply, barLeftParity]
  erw [DirectSum.toModule_lof]
  erw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.neg_apply,
    TensorProduct.tmul_neg, map_neg]
  rfl

private theorem dl_j {p : ℕ} {Y Z : A.Obj} (u : L M p Z) (a : (A.Hom Y Z).carrier) :
    DL M (p + 1) Y (j u a) = j (DL M p Z u) a - j (PL M p Z u) ((A.Hom Y Z).d a) := by
  simp only [DL, j_apply, barLeftDInt]
  erw [DirectSum.toModule_lof]
  erw [LinearMap.comp_apply, LinearMap.sub_apply, TensorProduct.map_tmul,
    TensorProduct.map_tmul, map_sub]
  rfl

private theorem mu_j₀ {Y Z : A.Obj} (u : L M 0 Z) (a : (A.Hom Y Z).carrier) :
    μ M 0 Y (j u a) = M.act (PL M 0 Z u) a := by
  simp only [μ, j_apply, barLeftMu]
  erw [DirectSum.toModule_lof]
  rfl

private theorem mu_j {p : ℕ} {Y Z : A.Obj} (a : (A.Hom Y Z).carrier)
    {W : A.Obj} (v : L M p W) (c : (A.Hom Z W).carrier) :
    μ M (p + 1) Y (j (j v c) a) =
      j (μ M p Z (j v c)) a - j (PL M p W v) (A.comp ((A.Hom Z W).parity c) a) := by
  simp only [μ, j_apply, barLeftMu]
  erw [DirectSum.toModule_lof]
  change DirectSum.lof k A.Obj (Factors M p Y) Z (μ M p Z (j v c) ⊗ₜ a) -
    directSumTensorLift (Factors M p Z)
      (fun T => contractPair (PL M p T) (A.comp.comp (A.Hom Z T).parity)
        (DirectSum.lof k A.Obj (Factors M p Y) T))
      (DirectSum.lof k A.Obj (Factors M p Z) W (v ⊗ₜ c) ⊗ₜ a) = _
  rw [directSumTensorLift_tmul, contractPair_tmul]
  rfl

private theorem di_b {p : ℕ} {X Y : A.Obj} (u : L M p Y) (a : (A.Hom X Y).carrier) :
    DI M X (b u a) = b (DL M p Y u) a + b (PL M p Y u) ((A.Hom X Y).d a) := by
  simp only [DI, b_apply, barDInt]
  erw [DirectSum.toModule_lof]
  erw [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.comp_apply,
    LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, map_add, map_add]
  rfl

private theorem db_b₀ {X Y : A.Obj} (u : L M 0 Y) (a : (A.Hom X Y).carrier) :
    DB M X (b u a) = 0 := by
  simp only [DB, b_apply, barDBar]
  erw [DirectSum.toModule_lof]
  rfl

private theorem db_b {p : ℕ} {X Y Z : A.Obj} (u : L M p Z)
    (c : (A.Hom Y Z).carrier) (a : (A.Hom X Y).carrier) :
    DB M X (b (j u c) a) = b (μ M p Y (j u c)) a - b (PL M p Z u) (A.comp c a) := by
  simp only [DB, j_apply, b_apply, barDBar]
  erw [DirectSum.toModule_lof]
  erw [LinearMap.comp_apply, DirectSum.toModule_lof]
  change (DirectSum.lof k ℕ (fun q => BarCol k A M q X) p)
    (DirectSum.lof k A.Obj (Factors M p X) Y (μ M p Y (j u c) ⊗ₜ a) -
      directSumTensorLift (Factors M p Y)
        (fun W => contractPair (PL M p W) A.comp (DirectSum.lof k A.Obj (Factors M p X) W))
        (DirectSum.lof k A.Obj (Factors M p Y) Z (u ⊗ₜ c) ⊗ₜ a)) = _
  erw [directSumTensorLift_tmul, contractPair_tmul, map_sub]
  rfl

private theorem act_b {p : ℕ} {X Y Z : A.Obj} (u : L M p Z)
    (c : (A.Hom Y Z).carrier) (a : (A.Hom X Y).carrier) :
    barAct k A M (b u c) a = b u (A.comp c a) := by
  simp only [barAct, b_apply]
  erw [DirectSum.toModule_lof, DirectSum.toModule_lof]
  simp [TensorProduct.curry_apply]
  rfl

private theorem aug_b₀ {X Y : A.Obj} (u : L M 0 Y) (a : (A.Hom X Y).carrier) :
    ε M X (b u a) = M.act u a := by
  simp only [ε, barAug, b_apply]
  erw [DirectSum.toModule_lof, DirectSum.toModule_lof]
  rfl

private theorem aug_b {p : ℕ} {X Y : A.Obj} (u : L M (p + 1) Y) (a : (A.Hom X Y).carrier) :
    ε M X (b u a) = 0 := by
  simp only [ε, barAug, b_apply]
  erw [DirectSum.toModule_lof]
  rfl

variable {f : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier}

private theorem fl_j {p : ℕ} {Y Z : A.Obj} (u : L M p Z) (a : (A.Hom Y Z).carrier) :
    FL f (p + 1) Y (j u a) = j (FL f p Z u) a := by
  simp only [FL, barLeftMap, j_apply]
  erw [DirectSum.toModule_lof]
  erw [LinearMap.comp_apply, TensorProduct.map_tmul]

private theorem f_b {p : ℕ} {X Y : A.Obj} (u : L M p Y) (a : (A.Hom X Y).carrier) :
    F f X (b u a) = b (FL f p Y u) a := by
  simp only [F, barMap, b_apply]
  erw [DirectSum.toModule_lof, LinearMap.comp_apply, DirectSum.toModule_lof]
  erw [LinearMap.comp_apply, TensorProduct.map_tmul]

/-! The total grading from the degrees of the tensor factors. -/

private theorem j_grade {p : ℕ} {Y Z : A.Obj} {i d : ℤ}
    {u : L M p Z} {a : (A.Hom Y Z).carrier}
    (hu : u ∈ LG M p Z i) (ha : a ∈ (A.Hom Y Z).grade d) :
    j u a ∈ LG M (p + 1) Y (i + d - 1) := by
  unfold LG barLeftGrade
  apply Submodule.mem_iSup_of_mem Z
  apply Submodule.mem_iSup_of_mem i
  have ha' : a ∈ (A.Hom Y Z).grade (i + d - 1 - i + 1) := by
    rwa [show i + d - 1 - i + 1 = d by omega]
  exact Submodule.mem_map.mpr ⟨⟨u, hu⟩ ⊗ₜ ⟨a, ha'⟩, trivial, by
    erw [LinearMap.comp_apply, TensorProduct.map_tmul]⟩

private theorem b_grade {p : ℕ} {X Y : A.Obj} {i d : ℤ}
    {u : L M p Y} {a : (A.Hom X Y).carrier}
    (hu : u ∈ LG M p Y i) (ha : a ∈ (A.Hom X Y).grade d) :
    b u a ∈ G M X (i + d) := by
  unfold G barGrade
  apply Submodule.mem_iSup_of_mem p
  apply Submodule.mem_iSup_of_mem Y
  apply Submodule.mem_iSup_of_mem i
  have ha' : a ∈ (A.Hom X Y).grade (i + d - i) := by
    rwa [show i + d - i = d by omega]
  exact Submodule.mem_map.mpr ⟨⟨u, hu⟩ ⊗ₜ ⟨a, ha'⟩, trivial, by
    erw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul]⟩

private theorem map_top_le_tmul {U V W : Type} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (T : U ⊗[k] V →ₗ[k] W) (S : Submodule k W) (h : ∀ u v, T (u ⊗ₜ v) ∈ S) :
    Submodule.map T ⊤ ≤ S := by
  rintro _ ⟨x, -, rfl⟩
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact S.zero_mem
  | tmul u v => exact h u v
  | add x y hx hy => rw [map_add]; exact S.add_mem hx hy

private theorem j_grade_le {p : ℕ} {Y : A.Obj} {n : ℤ} {S : Submodule k (L M (p + 1) Y)}
    (h : ∀ Z i (u : L M p Z) (a : (A.Hom Y Z).carrier),
      u ∈ LG M p Z i → a ∈ (A.Hom Y Z).grade (n - i + 1) → j u a ∈ S) :
    LG M (p + 1) Y n ≤ S := by
  unfold LG barLeftGrade
  refine iSup_le fun Z => iSup_le fun i => map_top_le_tmul _ S (fun u a => ?_)
  erw [LinearMap.comp_apply, TensorProduct.map_tmul]
  exact h Z i u a u.property a.property

private theorem b_grade_le {X : A.Obj} {n : ℤ} {S : Submodule k (B M X)}
    (h : ∀ p Y i (u : L M p Y) (a : (A.Hom X Y).carrier),
      u ∈ LG M p Y i → a ∈ (A.Hom X Y).grade (n - i) → b u a ∈ S) :
    G M X n ≤ S := by
  unfold G barGrade
  refine iSup_le fun p => iSup_le fun Y => iSup_le fun i => map_top_le_tmul _ S (fun u a => ?_)
  erw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul]
  exact h p Y i u a u.property a.property

private theorem j_grade_map {p : ℕ} {Y : A.Obj} {n : ℤ}
    {W : Type} [AddCommGroup W] [Module k W] (T : L M (p + 1) Y →ₗ[k] W)
    (S : Submodule k W)
    (h : ∀ Z i (u : L M p Z) (a : (A.Hom Y Z).carrier),
      u ∈ LG M p Z i → a ∈ (A.Hom Y Z).grade (n - i + 1) → T (j u a) ∈ S) :
    ∀ x ∈ LG M (p + 1) Y n, T x ∈ S :=
  j_grade_le (S := S.comap T) h

private theorem b_grade_map {X : A.Obj} {n : ℤ}
    {W : Type} [AddCommGroup W] [Module k W] (T : B M X →ₗ[k] W)
    (S : Submodule k W)
    (h : ∀ p Y i (u : L M p Y) (a : (A.Hom X Y).carrier),
      u ∈ LG M p Y i → a ∈ (A.Hom X Y).grade (n - i) → T (b u a) ∈ S) :
    ∀ x ∈ G M X n, T x ∈ S :=
  b_grade_le (S := S.comap T) h

private theorem graded_ext {U W : Type} [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W] (g : ℤ → Submodule k U) [DirectSum.Decomposition g]
    (f h : U →ₗ[k] W) (H : ∀ i u, u ∈ g i → f u = h u) (u : U) : f u = h u := by
  apply DFunLike.congr_fun _ u
  apply DirectSum.decompose_lhom_ext g
  intro i
  exact LinearMap.ext fun x => H i x x.property

private theorem bilinear_mem {U V W : Type} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (g : ℤ → Submodule k U) (h : ℤ → Submodule k V)
    [DirectSum.Decomposition g] [DirectSum.Decomposition h]
    (J : U →ₗ[k] V →ₗ[k] W) (S : Submodule k W)
    (H : ∀ i d u v, u ∈ g i → v ∈ h d → J u v ∈ S) (u : U) (v : V) :
    J u v ∈ S := by
  induction u using DirectSum.Decomposition.inductionOn g with
  | zero => simp
  | add x y hx hy => simpa only [map_add, LinearMap.add_apply] using S.add_mem hx hy
  | homogeneous u =>
    induction v using DirectSum.Decomposition.inductionOn h with
    | zero => simp
    | add x y hx hy => simpa only [map_add] using S.add_mem hx hy
    | homogeneous v => exact H _ _ u v u.property v.property

private def tensorPart {U V : Type} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] (g : ℤ → Submodule k U) (h : ℤ → Submodule k V)
    [DirectSum.Decomposition g] [DirectSum.Decomposition h] (n : ℤ) :
    U ⊗[k] V →ₗ[k] U ⊗[k] V :=
  (DirectSum.toModule k (ℤ × ℤ) _ fun ij =>
    if ij.1 + ij.2 = n then TensorProduct.map (g ij.1).subtype (h ij.2).subtype else 0).comp
    ((TensorProduct.directSum k k (fun i => g i) (fun i => h i)).toLinearMap.comp
      (TensorProduct.map (DirectSum.decomposeLinearEquiv g).toLinearMap
        (DirectSum.decomposeLinearEquiv h).toLinearMap))

private theorem tensorPart_tmul {U V : Type} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] (g : ℤ → Submodule k U) (h : ℤ → Submodule k V)
    [DirectSum.Decomposition g] [DirectSum.Decomposition h] (n i d : ℤ)
    (u : U) (v : V) (hu : u ∈ g i) (hv : v ∈ h d) :
    tensorPart g h n (u ⊗ₜ v) = if i + d = n then u ⊗ₜ v else 0 := by
  unfold tensorPart
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hu,
    DirectSum.decompose_of_mem _ hv, ← DirectSum.lof_eq_of k,
    TensorProduct.directSum_lof_tmul_lof, DirectSum.toModule_lof]
  split <;> simp_all

/- adapted from `internal_of_projections` in proofs/mo-438166.R1.H2.lean -/
private theorem internal_of_projections {U : Type} [AddCommGroup U] [Module k U]
    (S : ℤ → Submodule k U) (q : ℤ → U →ₗ[k] U)
    (hq : ∀ n i u, u ∈ S i → q n u = if i = n then u else 0)
    (htop : iSup S = ⊤) : DirectSum.IsInternal S := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top _ htop
  intro r
  rw [Submodule.disjoint_def]
  intro v hv hrest
  have hle : (⨆ (s : ℤ) (_ : s ≠ r), S s) ≤ (q r).ker := by
    refine iSup_le fun s => iSup_le fun hs w hw => ?_
    exact LinearMap.mem_ker.mpr (by rw [hq r s w hw, if_neg hs])
  have hz := LinearMap.mem_ker.mp (hle hrest)
  simpa [hq r r v hv] using hz

private theorem j_span {p : ℕ} {Y : A.Obj} {S : Submodule k (L M (p + 1) Y)}
    (h : ∀ Z (u : L M p Z) (a : (A.Hom Y Z).carrier), j u a ∈ S) : S = ⊤ := by
  have he : (S.mkQ : L M (p + 1) Y →ₗ[k] _) = 0 :=
    j_ext (fun Z u a => by simpa using (Submodule.Quotient.mk_eq_zero S).mpr (h Z u a))
  exact top_unique fun x _ => (Submodule.Quotient.mk_eq_zero S).mp (DFunLike.congr_fun he x)

private theorem b_span {X : A.Obj} {S : Submodule k (B M X)}
    (h : ∀ p Y (u : L M p Y) (a : (A.Hom X Y).carrier), b u a ∈ S) : S = ⊤ := by
  have he : (S.mkQ : B M X →ₗ[k] _) = 0 :=
    b_ext (fun p Y u a => by simpa using (Submodule.Quotient.mk_eq_zero S).mpr (h p Y u a))
  exact top_unique fun x _ => (Submodule.Quotient.mk_eq_zero S).mp (DFunLike.congr_fun he x)

private def leftProj {p : ℕ} (Y : A.Obj) (n : ℤ)
    [∀ Z, DirectSum.Decomposition (LG M p Z)] :
    L M (p + 1) Y →ₗ[k] L M (p + 1) Y :=
  DirectSum.toModule k A.Obj _ fun Z =>
    (DirectSum.lof k A.Obj (Factors M p Y) Z).comp
      (tensorPart (LG M p Z) (A.Hom Y Z).grade (n + 1))

private def barProj (X : A.Obj) (n : ℤ)
    [∀ p Y, DirectSum.Decomposition (LG M p Y)] : B M X →ₗ[k] B M X :=
  DirectSum.toModule k ℕ _ fun p =>
    (DirectSum.lof k ℕ (fun q => BarCol k A M q X) p).comp
      (DirectSum.toModule k A.Obj _ fun Y =>
        (DirectSum.lof k A.Obj (Factors M p X) Y).comp
          (tensorPart (LG M p Y) (A.Hom X Y).grade n))

private theorem left_internal (p : ℕ) (Y : A.Obj) : DirectSum.IsInternal (LG M p Y) := by
  induction p generalizing Y with
  | zero => exact DirectSum.Decomposition.isInternal (M.obj Y).grade
  | succ p ih =>
    letI (Z : A.Obj) : DirectSum.Decomposition (LG M p Z) := (ih Z).chooseDecomposition
    apply internal_of_projections _ (fun n => leftProj (M := M) (p := p) Y n)
    · intro n i u hu
      let t : L M (p + 1) Y →ₗ[k] L M (p + 1) Y :=
        if i = n then LinearMap.id else 0
      have he : LG M (p + 1) Y i ≤ (leftProj Y n).eqLocus t := by
        apply j_grade_le
        intro Z r v a hv ha
        change leftProj Y n (j v a) = t (j v a)
        have hdeg : r + (i - r + 1) = n + 1 ↔ i = n := by omega
        unfold leftProj
        erw [j_apply, DirectSum.toModule_lof, LinearMap.comp_apply,
          tensorPart_tmul _ _ _ _ _ _ _ hv ha, if_congr hdeg rfl rfl]
        by_cases hh : i = n
        · rw [if_pos hh]
          change _ = (if i = n then LinearMap.id else (0 : L M (p + 1) Y →ₗ[k] _)) _
          rw [if_pos hh]
          rfl
        · rw [if_neg hh]
          erw [map_zero]
          change _ = (if i = n then LinearMap.id else (0 : L M (p + 1) Y →ₗ[k] _)) _
          rw [if_neg hh]
          rfl
      have hv := LinearMap.mem_eqLocus.mp (he hu)
      by_cases hh : i = n <;> simpa [t, hh] using hv
    · apply j_span
      intro Z u a
      apply bilinear_mem (LG M p Z) (A.Hom Y Z).grade j _
        (fun i d v c hv hc => Submodule.mem_iSup_of_mem (i + d - 1) (j_grade hv hc))

private theorem bar_internal (M : RightDgMod k A) (X : A.Obj) :
    DirectSum.IsInternal (G M X) := by
  letI (p : ℕ) (Y : A.Obj) : DirectSum.Decomposition (LG M p Y) :=
    (left_internal p Y).chooseDecomposition
  apply internal_of_projections _ (fun n => barProj (M := M) X n)
  · intro n i u hu
    let t : B M X →ₗ[k] B M X := if i = n then LinearMap.id else 0
    have he : G M X i ≤ (barProj X n).eqLocus t := by
      apply b_grade_le
      intro p Y r v a hv ha
      change barProj X n (b v a) = t (b v a)
      have hdeg : r + (i - r) = n ↔ i = n := by omega
      unfold barProj
      erw [b_apply, DirectSum.toModule_lof, LinearMap.comp_apply, DirectSum.toModule_lof,
        LinearMap.comp_apply, tensorPart_tmul _ _ _ _ _ _ _ hv ha, if_congr hdeg rfl rfl]
      by_cases hh : i = n
      · rw [if_pos hh]
        change _ = (if i = n then LinearMap.id else (0 : B M X →ₗ[k] _)) _
        rw [if_pos hh]
        rfl
      · rw [if_neg hh]
        erw [map_zero, map_zero]
        change _ = (if i = n then LinearMap.id else (0 : B M X →ₗ[k] _)) _
        rw [if_neg hh]
        rfl
    have hv := LinearMap.mem_eqLocus.mp (he hu)
    by_cases hh : i = n <;> simpa [t, hh] using hv
  · apply b_span
    intro p Y u a
    apply bilinear_mem (LG M p Y) (A.Hom X Y).grade b _
      (fun i d v c hv hc => Submodule.mem_iSup_of_mem (i + d) (b_grade hv hc))


private theorem parity_grade (V : Cochain k) {n : ℤ} {x : V.carrier} (hx : x ∈ V.grade n) :
    V.parity x = (n.negOnePow : ℤ) • x := by
  simp only [Cochain.parity, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hx,
    ← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.smul_apply,
    Submodule.subtype_apply]

private theorem sign_add (i d : ℤ) :
    ((i + d).negOnePow : ℤ) = (i.negOnePow : ℤ) * (d.negOnePow : ℤ) := by
  rw [Int.negOnePow_add, Units.val_mul]

private theorem sign_succ (i : ℤ) : ((i + 1).negOnePow : ℤ) = -(i.negOnePow : ℤ) := by
  rw [Int.negOnePow_succ, Units.val_neg]

private theorem sign_pred (i : ℤ) : ((i - 1).negOnePow : ℤ) = -(i.negOnePow : ℤ) := by
  have h := sign_succ (i - 1)
  rw [sub_add_cancel] at h
  rw [h, neg_neg]

private theorem pl_grade {p : ℕ} {Y : A.Obj} {n : ℤ} {u : L M p Y}
    (hu : u ∈ LG M p Y n) : PL M p Y u = (n.negOnePow : ℤ) • u := by
  induction p generalizing Y n with
  | zero => exact parity_grade (M.obj Y) hu
  | succ p ih =>
    have hle : LG M (p + 1) Y n ≤ (PL M (p + 1) Y).eqLocus
        ((n.negOnePow : ℤ) • LinearMap.id) := by
      apply j_grade_le
      intro Z i v a hv ha
      change PL M (p + 1) Y (j v a) = (n.negOnePow : ℤ) • j v a
      have he : n = i + (n - i + 1) - 1 := by omega
      rw [pl_j, ih hv, parity_grade _ ha, j_zsmul, map_zsmul, smul_smul]
      conv_rhs => rw [he, sign_pred, sign_add, neg_smul]
    exact LinearMap.mem_eqLocus.mp (hle hu)

private theorem pHom (V : Cochain k) {i : ℤ} {x : V.carrier} (hx : x ∈ V.grade i) :
    V.parity x ∈ V.grade i := by
  rw [parity_grade V hx]
  exact zsmul_mem hx _

private theorem pLeft {p : ℕ} {Y : A.Obj} {n : ℤ} {u : L M p Y}
    (hu : u ∈ LG M p Y n) : PL M p Y u ∈ LG M p Y n := by
  rw [pl_grade hu]
  exact zsmul_mem hu _

private theorem dl_grade (p : ℕ) {Y : A.Obj} {n : ℤ} {u : L M p Y}
    (hu : u ∈ LG M p Y n) : DL M p Y u ∈ LG M p Y (n + 1) := by
  induction p generalizing Y n with
  | zero => exact (M.obj Y).d_grade _ _ hu
  | succ p ih =>
    refine j_grade_map (DL M (p + 1) Y) _ ?_ u hu
    intro Z i v a hv ha
    rw [dl_j]
    have h₁ := j_grade (ih hv) ha
    have h₂ := j_grade (pLeft hv) ((A.Hom Y Z).d_grade _ _ ha)
    rw [show i + 1 + (n - i + 1) - 1 = n + 1 by omega] at h₁
    rw [show i + (n - i + 1 + 1) - 1 = n + 1 by omega] at h₂
    exact Submodule.sub_mem _ h₁ h₂

private theorem mu_grade (p : ℕ) {Y : A.Obj} {n : ℤ} {u : L M (p + 1) Y}
    (hu : u ∈ LG M (p + 1) Y n) : μ M p Y u ∈ LG M p Y (n + 1) := by
  induction p generalizing Y n with
  | zero =>
    refine j_grade_map (μ M 0 Y) _ ?_ u hu
    intro Z i v a hv ha
    rw [mu_j₀]
    have h := M.act_grade (pLeft hv) ha
    rw [show i + (n - i + 1) = n + 1 by omega] at h
    exact h
  | succ p ih =>
    refine j_grade_map (μ M (p + 1) Y) _ ?_ u hu
    intro Z i v a hv ha
    refine j_grade_map ((μ M (p + 1) Y).comp ((j (p := p + 1)).flip a))
      (LG M (p + 1) Y (n + 1)) ?_ v hv
    intro W r w c hw hc
    change μ M (p + 1) Y (j (j w c) a) ∈ LG M (p + 1) Y (n + 1)
    rw [mu_j a w c]
    have h₀ := j_grade hw hc
    rw [show r + (i - r + 1) - 1 = i by omega] at h₀
    have h₁ := j_grade (ih h₀) ha
    have h₂ := j_grade (pLeft hw) (A.comp_grade (pHom _ hc) ha)
    rw [show i + 1 + (n - i + 1) - 1 = n + 1 by omega] at h₁
    rw [show r + (i - r + 1 + (n - i + 1)) - 1 = n + 1 by omega] at h₂
    exact Submodule.sub_mem _ h₁ h₂

private theorem di_grade {X : A.Obj} {n : ℤ} {u : B M X} (hu : u ∈ G M X n) :
    DI M X u ∈ G M X (n + 1) := by
  refine b_grade_map (DI M X) _ ?_ u hu
  intro p Y i v a hv ha
  rw [di_b]
  have h₁ := b_grade (dl_grade p hv) ha
  have h₂ := b_grade (pLeft hv) ((A.Hom X Y).d_grade _ _ ha)
  rw [show i + 1 + (n - i) = n + 1 by omega] at h₁
  rw [show i + (n - i + 1) = n + 1 by omega] at h₂
  exact Submodule.add_mem _ h₁ h₂

private theorem db_grade {X : A.Obj} {n : ℤ} {u : B M X} (hu : u ∈ G M X n) :
    DB M X u ∈ G M X (n + 1) := by
  refine b_grade_map (DB M X) _ ?_ u hu
  intro p Y i v a hv ha
  cases p with
  | zero => rw [db_b₀]; exact Submodule.zero_mem _
  | succ p =>
    refine j_grade_map ((DB M X).comp ((b (p := p + 1)).flip a)) (G M X (n + 1)) ?_ v hv
    intro Z r w c hw hc
    change DB M X (b (j w c) a) ∈ G M X (n + 1)
    rw [db_b]
    have h₀ := j_grade hw hc
    rw [show r + (i - r + 1) - 1 = i by omega] at h₀
    have h₁ := b_grade (mu_grade p h₀) ha
    have h₂ := b_grade (pLeft hw) (A.comp_grade hc ha)
    rw [show i + 1 + (n - i) = n + 1 by omega] at h₁
    rw [show r + (i - r + 1 + (n - i)) = n + 1 by omega] at h₂
    exact Submodule.sub_mem _ h₁ h₂

private theorem d_grade {X : A.Obj} {n : ℤ} {u : B M X} (hu : u ∈ G M X n) :
    D M X u ∈ G M X (n + 1) :=
  Submodule.add_mem _ (di_grade hu) (db_grade hu)

private theorem graded_parity {U W : Type} [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W] (g : ℤ → Submodule k U) (h : ℤ → Submodule k W)
    [DirectSum.Decomposition g] (q : U →ₗ[k] U) (r : W →ₗ[k] W) (T : U →ₗ[k] W)
    (n : ℤ) (hq : ∀ i u, u ∈ g i → q u = (i.negOnePow : ℤ) • u)
    (hr : ∀ i w, w ∈ h i → r w = (i.negOnePow : ℤ) • w)
    (hT : ∀ i u, u ∈ g i → T u ∈ h (n + i)) (u : U) :
    r (T u) = (n.negOnePow : ℤ) • T (q u) := by
  refine graded_ext g (r.comp T) ((n.negOnePow : ℤ) • T.comp q) ?_ u
  intro i v hv
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, hr _ _ (hT _ _ hv), hq _ _ hv,
    map_zsmul, smul_smul, sign_add]

private theorem graded_inv {U : Type} [AddCommGroup U] [Module k U]
    (g : ℤ → Submodule k U) [DirectSum.Decomposition g] (q : U →ₗ[k] U)
    (hq : ∀ i u, u ∈ g i → q u = (i.negOnePow : ℤ) • u) (u : U) :
    q (q u) = u := by
  refine graded_ext g (q.comp q) LinearMap.id ?_ u
  intro i v hv
  simp only [LinearMap.comp_apply, LinearMap.id_apply, hq i v hv, map_zsmul, smul_smul,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

@[local simp] private theorem parity_sq (V : Cochain k) (x : V.carrier) :
    V.parity (V.parity x) = x :=
  graded_inv V.grade V.parity (fun _ _ => parity_grade V) x

@[local simp] private theorem pl_sq {p : ℕ} {Y : A.Obj} (u : L M p Y) :
    PL M p Y (PL M p Y u) = u := by
  letI : DirectSum.Decomposition (LG M p Y) := (left_internal p Y).chooseDecomposition
  exact graded_inv (LG M p Y) (PL M p Y) (fun _ _ => pl_grade) u

private theorem parity_d (V : Cochain k) (x : V.carrier) :
    V.parity (V.d x) = -V.d (V.parity x) := by
  have h := graded_parity V.grade V.grade V.parity V.parity V.d 1
    (fun _ _ => parity_grade V) (fun _ _ => parity_grade V)
    (fun i v hv => by rw [add_comm]; exact V.d_grade i v hv) x
  simpa [Int.negOnePow_one] using h

private theorem pl_dl {p : ℕ} {Y : A.Obj} (u : L M p Y) :
    PL M p Y (DL M p Y u) = -DL M p Y (PL M p Y u) := by
  letI : DirectSum.Decomposition (LG M p Y) := (left_internal p Y).chooseDecomposition
  have h := graded_parity (LG M p Y) (LG M p Y) (PL M p Y) (PL M p Y) (DL M p Y) 1
    (fun _ _ => pl_grade) (fun _ _ => pl_grade)
    (fun i v hv => by rw [add_comm]; exact dl_grade p hv) u
  simpa [Int.negOnePow_one] using h

private theorem pl_mu {p : ℕ} {Y : A.Obj} (u : L M (p + 1) Y) :
    PL M p Y (μ M p Y u) = -μ M p Y (PL M (p + 1) Y u) := by
  letI : DirectSum.Decomposition (LG M (p + 1) Y) := (left_internal (p + 1) Y).chooseDecomposition
  have h := graded_parity (LG M (p + 1) Y) (LG M p Y)
    (PL M (p + 1) Y) (PL M p Y) (μ M p Y) 1
    (fun _ _ => pl_grade) (fun _ _ => pl_grade)
    (fun i v hv => by rw [add_comm]; exact mu_grade p hv) u
  simpa [Int.negOnePow_one] using h

private theorem parity_comp {X Y Z : A.Obj} (c : (A.Hom Y Z).carrier) (a : (A.Hom X Y).carrier) :
    (A.Hom X Z).parity (A.comp c a) = A.comp ((A.Hom Y Z).parity c) ((A.Hom X Y).parity a) := by
  refine graded_ext (A.Hom Y Z).grade ((A.Hom X Z).parity.comp (A.comp.flip a))
    ((A.comp.flip ((A.Hom X Y).parity a)).comp (A.Hom Y Z).parity) ?_ c
  intro i c hc
  refine graded_ext (A.Hom X Y).grade ((A.Hom X Z).parity.comp (A.comp c))
    ((A.comp ((A.Hom Y Z).parity c)).comp (A.Hom X Y).parity) ?_ a
  intro d a ha
  simp only [LinearMap.comp_apply, parity_grade _ (A.comp_grade hc ha),
    parity_grade _ hc, parity_grade _ ha, map_zsmul, LinearMap.smul_apply,
    smul_smul, sign_add]
  congr 1
  exact mul_comm _ _

private theorem parity_act {X Y : A.Obj} (u : (M.obj Y).carrier) (a : (A.Hom X Y).carrier) :
    (M.obj X).parity (M.act u a) = M.act ((M.obj Y).parity u) ((A.Hom X Y).parity a) := by
  refine graded_ext (M.obj Y).grade ((M.obj X).parity.comp (M.act.flip a))
    ((M.act.flip ((A.Hom X Y).parity a)).comp (M.obj Y).parity) ?_ u
  intro i u hu
  refine graded_ext (A.Hom X Y).grade ((M.obj X).parity.comp (M.act u))
    ((M.act ((M.obj Y).parity u)).comp (A.Hom X Y).parity) ?_ a
  intro d a ha
  simp only [LinearMap.comp_apply, parity_grade _ (M.act_grade hu ha),
    parity_grade _ hu, parity_grade _ ha, map_zsmul, LinearMap.smul_apply,
    smul_smul, sign_add]
  congr 1
  exact mul_comm _ _

private theorem diff_comp {X Y Z : A.Obj} (c : (A.Hom Y Z).carrier) (a : (A.Hom X Y).carrier) :
    (A.Hom X Z).d (A.comp c a) =
      A.comp ((A.Hom Y Z).d c) a + A.comp ((A.Hom Y Z).parity c) ((A.Hom X Y).d a) := by
  refine graded_ext (A.Hom Y Z).grade ((A.Hom X Z).d.comp (A.comp.flip a))
    ((A.comp.flip a).comp (A.Hom Y Z).d +
      (A.comp.flip ((A.Hom X Y).d a)).comp (A.Hom Y Z).parity) ?_ c
  intro i v hv
  simpa [LinearMap.comp_apply, parity_grade _ hv] using A.d_comp (f := a) hv

private theorem diff_act {X Y : A.Obj} (u : (M.obj Y).carrier) (a : (A.Hom X Y).carrier) :
    (M.obj X).d (M.act u a) =
      M.act ((M.obj Y).d u) a + M.act ((M.obj Y).parity u) ((A.Hom X Y).d a) := by
  refine graded_ext (M.obj Y).grade ((M.obj X).d.comp (M.act.flip a))
    ((M.act.flip a).comp (M.obj Y).d +
      (M.act.flip ((A.Hom X Y).d a)).comp (M.obj Y).parity) ?_ u
  intro i v hv
  simpa [LinearMap.comp_apply, parity_grade _ hv] using M.d_act (a := a) hv


private theorem eq_on_b {X : A.Obj} {W : Type} [AddCommGroup W] [Module k W]
    (f g : B M X →ₗ[k] W)
    (h : ∀ p Y (u : L M p Y) (a : (A.Hom X Y).carrier), f (b u a) = g (b u a))
    (x : B M X) : f x = g x := DFunLike.congr_fun (b_ext h) x

private theorem pl_mu_j {p : ℕ} {Y Z : A.Obj} (v : L M p Z) (c : (A.Hom Y Z).carrier) :
    PL M p Y (μ M p Y (j v c)) = μ M p Y (j (PL M p Z v) ((A.Hom Y Z).parity c)) := by
  rw [pl_mu, pl_j, map_neg, neg_neg]

/-! The internal and bar differentials square to zero and anticommute. -/

private theorem dl_sq (p : ℕ) {Y : A.Obj} (u : L M p Y) :
    DL M p Y (DL M p Y u) = 0 := by
  induction p generalizing Y with
  | zero => exact (M.obj Y).d_comp_d u
  | succ p ih =>
    refine eq_on_j ((DL M (p + 1) Y).comp (DL M (p + 1) Y)) 0 ?_ u
    intro Z v a
    change DL M (p + 1) Y (DL M (p + 1) Y (j v a)) = 0
    simp only [dl_j, map_sub, ih, pl_dl, j_neg, (A.Hom Y Z).d_comp_d, map_zero]
    abel

private theorem mu_sq (p : ℕ) {Y : A.Obj} (u : L M (p + 2) Y) :
    μ M p Y (μ M (p + 1) Y u) = 0 := by
  induction p generalizing Y with
  | zero =>
    refine eq_on_j ((μ M 0 Y).comp (μ M 1 Y)) 0 ?_ u
    intro Z v a
    refine eq_on_j (((μ M 0 Y).comp (μ M 1 Y)).comp ((j (p := 1)).flip a)) 0 ?_ v
    intro W w c
    change μ M 0 Y (μ M 1 Y (j (j w c) a)) = 0
    simp only [mu_j, mu_j₀, map_sub]
    erw [mu_j₀]
    exact sub_eq_zero.mpr ((congrArg (fun x => M.act x a)
      (parity_act (M := M) ((M.obj W).parity w) c)).trans
      (M.act_assoc ((M.obj W).parity ((M.obj W).parity w)) ((A.Hom Z W).parity c) a))
  | succ p ih =>
    refine eq_on_j ((μ M (p + 1) Y).comp (μ M (p + 2) Y)) 0 ?_ u
    intro Z v a
    refine eq_on_j (((μ M (p + 1) Y).comp (μ M (p + 2) Y)).comp
      ((j (p := p + 2)).flip a)) 0 ?_ v
    intro W w c
    refine eq_on_j ((((μ M (p + 1) Y).comp (μ M (p + 2) Y)).comp
      ((j (p := p + 2)).flip a)).comp ((j (p := p + 1)).flip c)) 0 ?_ w
    intro T t e
    change μ M (p + 1) Y (μ M (p + 2) Y (j (j (j t e) c) a)) = 0
    have hz := ih (j (j t e) c)
    rw [mu_j, map_sub] at hz
    have h := sub_eq_zero.mp hz
    simp only [mu_j, pl_j, map_sub, map_neg, pl_mu_j, pl_sq, parity_comp, parity_sq, A.comp_assoc,
      h, LinearMap.sub_apply, LinearMap.neg_apply]
    abel

private theorem dl_mu (p : ℕ) {Y : A.Obj} (u : L M (p + 1) Y) :
    DL M p Y (μ M p Y u) = -μ M p Y (DL M (p + 1) Y u) := by
  induction p generalizing Y with
  | zero =>
    refine eq_on_j ((DL M 0 Y).comp (μ M 0 Y)) (-(μ M 0 Y).comp (DL M 1 Y)) ?_ u
    intro Z v a
    change DL M 0 Y (μ M 0 Y (j v a)) = -μ M 0 Y (DL M 1 Y (j v a))
    simp only [dl_j, mu_j₀, map_sub]
    let w : (M.obj Z).carrier := v
    change (M.obj Y).d (M.act ((M.obj Z).parity w) a) =
      -(M.act ((M.obj Z).parity ((M.obj Z).d w)) a -
        M.act ((M.obj Z).parity ((M.obj Z).parity w)) ((A.Hom Y Z).d a))
    rw [diff_act, parity_d]
    simp only [map_neg, LinearMap.neg_apply]
    abel
  | succ p ih =>
    refine eq_on_j ((DL M (p + 1) Y).comp (μ M (p + 1) Y))
      (-(μ M (p + 1) Y).comp (DL M (p + 2) Y)) ?_ u
    intro Z v a
    refine eq_on_j (((DL M (p + 1) Y).comp (μ M (p + 1) Y)).comp ((j (p := p + 1)).flip a))
      ((-(μ M (p + 1) Y).comp (DL M (p + 2) Y)).comp ((j (p := p + 1)).flip a)) ?_ v
    intro W w c
    change DL M (p + 1) Y (μ M (p + 1) Y (j (j w c) a)) =
      -μ M (p + 1) Y (DL M (p + 2) Y (j (j w c) a))
    have h := ih (j w c)
    rw [dl_j, map_sub] at h
    simp only [mu_j, dl_j, map_sub, map_neg, pl_mu_j, pl_j, diff_comp, parity_d, parity_sq, map_add,
      pl_sq, h, LinearMap.sub_apply, LinearMap.neg_apply]
    have hp := pl_dl w
    rw [show DL M p W (PL M p W w) = -PL M p W (DL M p W w) by rw [hp, neg_neg]]
    simp only [j_neg]
    abel

private theorem di_sq {X : A.Obj} (x : B M X) : DI M X (DI M X x) = 0 := by
  refine eq_on_b ((DI M X).comp (DI M X)) 0 ?_ x
  intro p Y u a
  change DI M X (DI M X (b u a)) = 0
  simp only [di_b, map_add, dl_sq, pl_dl, b_neg, (A.Hom X Y).d_comp_d, map_zero]
  abel

private theorem db_sq {X : A.Obj} (x : B M X) : DB M X (DB M X x) = 0 := by
  refine eq_on_b ((DB M X).comp (DB M X)) 0 ?_ x
  intro p Y u a
  change DB M X (DB M X (b u a)) = 0
  cases p with
  | zero => rw [db_b₀, map_zero]
  | succ p =>
    refine eq_on_j (((DB M X).comp (DB M X)).comp ((b (p := p + 1)).flip a)) 0 ?_ u
    intro Z v c
    change DB M X (DB M X (b (j v c) a)) = 0
    cases p with
    | zero => simp only [db_b, map_sub, db_b₀, sub_self]
    | succ p =>
      refine eq_on_j ((((DB M X).comp (DB M X)).comp ((b (p := p + 2)).flip a)).comp
        ((j (p := p + 1)).flip c)) 0 ?_ v
      intro W w e
      change DB M X (DB M X (b (j (j w e) c) a)) = 0
      have hz := mu_sq p (j (j w e) c)
      rw [mu_j, map_sub] at hz
      have h := sub_eq_zero.mp hz
      simp only [db_b, mu_j, pl_j, map_sub, map_neg, pl_mu_j, pl_sq, A.comp_assoc, h,
        LinearMap.sub_apply, LinearMap.neg_apply]
      abel

private theorem di_db {X : A.Obj} (x : B M X) : DI M X (DB M X x) = -DB M X (DI M X x) := by
  refine eq_on_b ((DI M X).comp (DB M X)) (-(DB M X).comp (DI M X)) ?_ x
  intro p Y u a
  change DI M X (DB M X (b u a)) = -DB M X (DI M X (b u a))
  cases p with
  | zero => simp only [db_b₀, di_b, map_zero, map_add, add_zero, neg_zero]
  | succ p =>
    refine eq_on_j (((DI M X).comp (DB M X)).comp ((b (p := p + 1)).flip a))
      ((-(DB M X).comp (DI M X)).comp ((b (p := p + 1)).flip a)) ?_ u
    intro Z v c
    change DI M X (DB M X (b (j v c) a)) = -DB M X (DI M X (b (j v c) a))
    have h := dl_mu p (j v c)
    rw [dl_j, map_sub] at h
    simp only [di_b, db_b, dl_j, map_add, map_sub, map_neg, pl_mu_j, pl_j, diff_comp, pl_sq, h,
      LinearMap.sub_apply, LinearMap.neg_apply]
    have hp := pl_dl v
    rw [show DL M p Z (PL M p Z v) = -PL M p Z (DL M p Z v) by rw [hp, neg_neg]]
    simp only [b_neg]
    abel

private theorem d_sq {X : A.Obj} (x : B M X) : D M X (D M X x) = 0 := by
  simp only [D, barD, LinearMap.add_apply, map_add, di_sq, db_sq, di_db, zero_add, add_zero]
  abel


private theorem d_apply {X : A.Obj} (x : B M X) : D M X x = DI M X x + DB M X x := rfl

private theorem act_grade {X Y : A.Obj} {i d : ℤ} {x : B M Y}
    {a : (A.Hom X Y).carrier} (hx : x ∈ G M Y i) (ha : a ∈ (A.Hom X Y).grade d) :
    barAct k A M x a ∈ G M X (i + d) := by
  refine b_grade_map ((barAct k A M).flip a) _ ?_ x hx
  intro p Z r u c hu hc
  change barAct k A M (b u c) a ∈ G M X (i + d)
  rw [act_b]
  have h := b_grade hu (A.comp_grade hc ha)
  rwa [show r + (i - r + d) = i + d by omega] at h

private theorem act_id {X : A.Obj} (x : B M X) : barAct k A M x (A.id X) = x := by
  refine eq_on_b ((barAct k A M).flip (A.id X)) LinearMap.id ?_ x
  intro p Y u a
  change barAct k A M (b u a) (A.id X) = b u a
  rw [act_b, A.comp_id]

private theorem act_assoc {X Y Z : A.Obj} (x : B M Z) (c : (A.Hom Y Z).carrier)
    (a : (A.Hom X Y).carrier) :
    barAct k A M (barAct k A M x c) a = barAct k A M x (A.comp c a) := by
  refine eq_on_b (((barAct k A M).flip a).comp ((barAct k A M).flip c))
    ((barAct k A M).flip (A.comp c a)) ?_ x
  intro p W u e
  change barAct k A M (barAct k A M (b u e) c) a = barAct k A M (b u e) (A.comp c a)
  simp only [act_b, A.comp_assoc]

private def BP (M : RightDgMod k A) (X : A.Obj) : B M X →ₗ[k] B M X :=
  DirectSum.toModule k ℕ _ fun p =>
    (DirectSum.lof k ℕ (fun q => BarCol k A M q X) p).comp
      (DirectSum.toModule k A.Obj _ fun Y =>
        (DirectSum.lof k A.Obj (Factors M p X) Y).comp
          (TensorProduct.map (PL M p Y) (A.Hom X Y).parity))

private theorem bp_b {p : ℕ} {X Y : A.Obj} (u : L M p Y) (a : (A.Hom X Y).carrier) :
    BP M X (b u a) = b (PL M p Y u) ((A.Hom X Y).parity a) := by
  unfold BP
  erw [b_apply, DirectSum.toModule_lof, LinearMap.comp_apply, DirectSum.toModule_lof]
  rfl

private theorem bp_grade {X : A.Obj} {i : ℤ} {x : B M X} (hx : x ∈ G M X i) :
    BP M X x = (i.negOnePow : ℤ) • x := by
  have hle : G M X i ≤ (BP M X).eqLocus ((i.negOnePow : ℤ) • LinearMap.id) := by
    apply b_grade_le
    intro p Y r u a hu ha
    change BP M X (b u a) = (i.negOnePow : ℤ) • b u a
    rw [bp_b, pl_grade hu, parity_grade _ ha, b_zsmul, map_zsmul, smul_smul]
    rw [← sign_add, show r + (i - r) = i by omega]
  exact LinearMap.mem_eqLocus.mp (hle hx)

private theorem di_act {X Y : A.Obj} (x : B M Y) (a : (A.Hom X Y).carrier) :
    DI M X (barAct k A M x a) =
      barAct k A M (DI M Y x) a + barAct k A M (BP M Y x) ((A.Hom X Y).d a) := by
  refine eq_on_b ((DI M X).comp ((barAct k A M).flip a))
    (((barAct k A M).flip a).comp (DI M Y) +
      ((barAct k A M).flip ((A.Hom X Y).d a)).comp (BP M Y)) ?_ x
  intro p Z u c
  change DI M X (barAct k A M (b u c) a) =
    barAct k A M (DI M Y (b u c)) a + barAct k A M (BP M Y (b u c)) ((A.Hom X Y).d a)
  simp only [act_b, di_b, bp_b, diff_comp, map_add, LinearMap.add_apply]
  abel

private theorem db_act {X Y : A.Obj} (x : B M Y) (a : (A.Hom X Y).carrier) :
    DB M X (barAct k A M x a) = barAct k A M (DB M Y x) a := by
  refine eq_on_b ((DB M X).comp ((barAct k A M).flip a))
    (((barAct k A M).flip a).comp (DB M Y)) ?_ x
  intro p Z u c
  cases p with
  | zero =>
    change DB M X (barAct k A M (b u c) a) = barAct k A M (DB M Y (b u c)) a
    simp only [act_b, db_b₀, map_zero, LinearMap.zero_apply]
  | succ p =>
    refine eq_on_j (((DB M X).comp ((barAct k A M).flip a)).comp ((b (p := p + 1)).flip c))
      ((((barAct k A M).flip a).comp (DB M Y)).comp ((b (p := p + 1)).flip c)) ?_ u
    intro W v e
    change DB M X (barAct k A M (b (j v e) c) a) = barAct k A M (DB M Y (b (j v e) c)) a
    simp only [act_b, db_b, map_sub, LinearMap.sub_apply, A.comp_assoc]

private theorem d_act {X Y : A.Obj} {i : ℤ} {x : B M Y}
    {a : (A.Hom X Y).carrier} (hx : x ∈ G M Y i) :
    D M X (barAct k A M x a) = barAct k A M (D M Y x) a +
      (i.negOnePow : ℤ) • barAct k A M x ((A.Hom X Y).d a) := by
  simp only [d_apply, di_act, db_act, bp_grade hx, map_zsmul, map_add, LinearMap.smul_apply,
    LinearMap.add_apply]
  abel

private theorem aug_act {X Y : A.Obj} (x : B M Y) (a : (A.Hom X Y).carrier) :
    ε M X (barAct k A M x a) = M.act (ε M Y x) a := by
  refine eq_on_b ((ε M X).comp ((barAct k A M).flip a)) ((M.act.flip a).comp (ε M Y)) ?_ x
  intro p Z u c
  change ε M X (barAct k A M (b u c) a) = M.act (ε M Y (b u c)) a
  cases p with
  | zero =>
    simp only [act_b, aug_b₀]
    exact (M.act_assoc u c a).symm
  | succ p => simp only [act_b, aug_b, map_zero, LinearMap.zero_apply]

private theorem aug_grade {X : A.Obj} {i : ℤ} {x : B M X} (hx : x ∈ G M X i) :
    ε M X x ∈ (M.obj X).grade i := by
  refine b_grade_map (ε M X) _ ?_ x hx
  intro p Y r u a hu ha
  cases p with
  | zero =>
    rw [aug_b₀]
    have h := M.act_grade hu ha
    rwa [show r + (i - r) = i by omega] at h
  | succ p => rw [aug_b]; exact Submodule.zero_mem _

private theorem aug_di {X : A.Obj} (x : B M X) : ε M X (DI M X x) = (M.obj X).d (ε M X x) := by
  refine eq_on_b ((ε M X).comp (DI M X)) ((M.obj X).d.comp (ε M X)) ?_ x
  intro p Y u a
  change ε M X (DI M X (b u a)) = (M.obj X).d (ε M X (b u a))
  cases p with
  | zero =>
    simp only [di_b, aug_b₀, map_add]
    exact (diff_act (M := M) u a).symm
  | succ p => simp only [di_b, aug_b, map_add, map_zero, add_zero]

private theorem aug_db {X : A.Obj} (x : B M X) : ε M X (DB M X x) = 0 := by
  refine eq_on_b ((ε M X).comp (DB M X)) 0 ?_ x
  intro p Y u a
  cases p with
  | zero =>
    change ε M X (DB M X (b u a)) = 0
    rw [db_b₀, map_zero]
  | succ p =>
    refine eq_on_j (((ε M X).comp (DB M X)).comp ((b (p := p + 1)).flip a)) 0 ?_ u
    intro Z v c
    change ε M X (DB M X (b (j v c) a)) = 0
    cases p with
    | zero =>
      simp only [db_b, mu_j₀, aug_b₀, map_sub]
      erw [aug_b₀]
      exact sub_eq_zero.mpr (M.act_assoc (PL M 0 Z v) c a)
    | succ p => simp only [db_b, aug_b, map_sub, sub_self]

private theorem aug_d {X : A.Obj} (x : B M X) : (M.obj X).d (ε M X x) = ε M X (D M X x) := by
  simp only [d_apply, map_add, aug_di, aug_db, add_zero]

/-! The augmentation is an objectwise homotopy equivalence. -/

private def sectionAug (M : RightDgMod k A) (X : A.Obj) : (M.obj X).carrier →ₗ[k] B M X :=
  (b (p := 0) (X := X)).flip (A.id X)

@[local simp] private theorem section_apply {X : A.Obj} (x : (M.obj X).carrier) :
    sectionAug M X x = b (p := 0) x (A.id X) := rfl

private theorem section_grade {X : A.Obj} {i : ℤ} {x : (M.obj X).carrier}
    (hx : x ∈ (M.obj X).grade i) : sectionAug M X x ∈ G M X i := by
  have h := b_grade (M := M) (p := 0) hx (A.id_mem X)
  simpa only [add_zero, section_apply] using h

private theorem section_d {X : A.Obj} (x : (M.obj X).carrier) :
    D M X (sectionAug M X x) = sectionAug M X ((M.obj X).d x) := by
  erw [section_apply, d_apply, di_b, db_b₀, A.d_id]
  rw [map_zero, add_zero, add_zero]
  rfl

private theorem aug_section {X : A.Obj} (x : (M.obj X).carrier) :
    ε M X (sectionAug M X x) = x := by
  erw [section_apply, aug_b₀]
  exact M.act_id x

/-- Append the identity after moving the final factor into a suspended slot. -/
private def H (M : RightDgMod k A) (X : A.Obj) : B M X →ₗ[k] B M X :=
  DirectSum.toModule k ℕ _ fun p =>
    DirectSum.toModule k A.Obj _ fun Y =>
      -(((b (p := p + 1) (X := X)).flip (A.id X)).comp
        ((TensorProduct.lift (j (p := p) (Y := X) (Z := Y))).comp
          (TensorProduct.map (PL M p Y) LinearMap.id)))

private theorem h_b {p : ℕ} {X Y : A.Obj} (u : L M p Y) (a : (A.Hom X Y).carrier) :
    H M X (b u a) = -b (j (PL M p Y u) a) (A.id X) := by
  unfold H
  erw [b_apply, DirectSum.toModule_lof, DirectSum.toModule_lof]
  rfl

private theorem h_grade {X : A.Obj} {i : ℤ} {x : B M X} (hx : x ∈ G M X i) :
    H M X x ∈ G M X (i - 1) := by
  refine b_grade_map (H M X) _ ?_ x hx
  intro p Y r u a hu ha
  rw [h_b]
  have hh := b_grade (j_grade (pLeft hu) ha) (A.id_mem X)
  rw [show r + (i - r) - 1 + 0 = i - 1 by omega] at hh
  exact Submodule.neg_mem _ hh

private theorem di_h {X : A.Obj} (x : B M X) :
    DI M X (H M X x) + H M X (DI M X x) = 0 := by
  refine eq_on_b ((DI M X).comp (H M X) + (H M X).comp (DI M X)) 0 ?_ x
  intro p Y u a
  change DI M X (H M X (b u a)) + H M X (DI M X (b u a)) = 0
  simp only [h_b, di_b, dl_j, map_neg, map_add, b_sub, A.d_id, map_zero, add_zero, pl_sq, pl_dl,
    LinearMap.neg_apply]
  have hp := pl_dl u
  rw [show DL M p Y (PL M p Y u) = -PL M p Y (DL M p Y u) by rw [hp, neg_neg]]
  simp only [j_neg, b_neg]
  abel

private theorem db_h {X : A.Obj} (x : B M X) :
    DB M X (H M X x) + H M X (DB M X x) = x - sectionAug M X (ε M X x) := by
  refine eq_on_b ((DB M X).comp (H M X) + (H M X).comp (DB M X))
    (LinearMap.id - (sectionAug M X).comp (ε M X)) ?_ x
  intro p Y u a
  change DB M X (H M X (b u a)) + H M X (DB M X (b u a)) =
    b u a - sectionAug M X (ε M X (b u a))
  cases p with
  | zero =>
    simp only [h_b, db_b, db_b₀, mu_j₀, aug_b₀, section_apply, map_neg, map_zero, add_zero, pl_sq,
      A.comp_id, neg_sub]
  | succ p =>
    refine eq_on_j (((DB M X).comp (H M X) + (H M X).comp (DB M X)).comp
      ((b (p := p + 1)).flip a))
      ((LinearMap.id - (sectionAug M X).comp (ε M X)).comp ((b (p := p + 1)).flip a)) ?_ u
    intro Z v c
    change DB M X (H M X (b (j v c) a)) + H M X (DB M X (b (j v c) a)) =
      b (j v c) a - sectionAug M X (ε M X (b (j v c) a))
    simp only [h_b, db_b, map_neg, map_sub, pl_sq, A.comp_id, pl_j, aug_b, map_zero, sub_zero, mu_j,
      parity_sq, pl_mu_j, neg_neg, LinearMap.sub_apply, LinearMap.neg_apply]
    abel

private theorem contraction {X : A.Obj} (x : B M X) :
    D M X (H M X x) + H M X (D M X x) = x - sectionAug M X (ε M X x) := by
  simp only [d_apply, map_add]
  rw [show DI M X (H M X x) + DB M X (H M X x) + (H M X (DI M X x) + H M X (DB M X x)) =
      (DI M X (H M X x) + H M X (DI M X x)) + (DB M X (H M X x) + H M X (DB M X x)) by abel]
  rw [di_h, db_h, zero_add]

private theorem quasi (M : RightDgMod k A) (X : A.Obj) :
    IsQuasiIso (G M X) (D M X) (M.obj X).grade (M.obj X).d (ε M X) := by
  refine ⟨fun _ _ => aug_grade, aug_d, fun n => ⟨?_, ?_⟩⟩
  · intro w hw hwz
    refine ⟨sectionAug M X w, section_grade hw, ?_, 0, Submodule.zero_mem _, ?_⟩
    · rw [section_d, hwz, map_zero]
    · rw [aug_section, sub_self, map_zero]
  · rintro v hv hvz ⟨u, hu, he⟩
    refine ⟨H M X v + sectionAug M X u, Submodule.add_mem _ (h_grade hv) (section_grade hu), ?_⟩
    have hc := contraction v
    rw [hvz, map_zero, add_zero] at hc
    rw [map_add, hc, section_d, ← he, sub_add_cancel]


/-! Functoriality on homogeneous morphisms and naturality of the augmentation. -/

@[local simp] private theorem fl₀ (Y : A.Obj) : FL f 0 Y = f Y := rfl

private theorem fl_add (g : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier) (p : ℕ) (Y : A.Obj) :
    FL (fun Z => f Z + g Z) p Y = FL f p Y + FL g p Y := by
  induction p generalizing Y with
  | zero => rfl
  | succ p ih =>
    apply j_ext
    intro Z u a
    simp only [LinearMap.add_apply, fl_j, ih, map_add]

private theorem fl_smul (s : k) (p : ℕ) (Y : A.Obj) :
    FL (fun Z => s • f Z) p Y = s • FL f p Y := by
  induction p generalizing Y with
  | zero => rfl
  | succ p ih =>
    apply j_ext
    intro Z u a
    simp only [LinearMap.smul_apply, fl_j, ih, j_smul]

private theorem fl_id (M : RightDgMod k A) (p : ℕ) (Y : A.Obj) :
    FL (M := M) (N := M) (fun _ => LinearMap.id) p Y = LinearMap.id := by
  induction p generalizing Y with
  | zero => rfl
  | succ p ih =>
    apply j_ext
    intro Z u a
    simp only [fl_j, ih, LinearMap.id_apply]

private theorem fl_comp (g : ∀ X, (N.obj X).carrier →ₗ[k] (P.obj X).carrier) (p : ℕ) (Y : A.Obj) :
    FL (fun Z => (g Z).comp (f Z)) p Y = (FL g p Y).comp (FL f p Y) := by
  induction p generalizing Y with
  | zero => rfl
  | succ p ih =>
    apply j_ext
    intro Z u a
    simp only [LinearMap.comp_apply, fl_j, ih]

private theorem f_add (g : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier) (X : A.Obj) :
    F (fun Y => f Y + g Y) X = F f X + F g X := by
  apply b_ext
  intro p Y u a
  simp only [f_b, fl_add, LinearMap.add_apply, map_add]

private theorem f_smul (s : k) (X : A.Obj) :
    F (fun Y => s • f Y) X = s • F f X := by
  apply b_ext
  intro p Y u a
  simp only [f_b, fl_smul, LinearMap.smul_apply, b_smul]

private theorem f_id (M : RightDgMod k A) (X : A.Obj) :
    F (M := M) (N := M) (fun _ => LinearMap.id) X = LinearMap.id := by
  apply b_ext
  intro p Y u a
  simp only [f_b, fl_id, LinearMap.id_apply]

private theorem f_comp (g : ∀ X, (N.obj X).carrier →ₗ[k] (P.obj X).carrier) (X : A.Obj) :
    F (fun Y => (g Y).comp (f Y)) X = (F g X).comp (F f X) := by
  apply b_ext
  intro p Y u a
  simp only [f_b, fl_comp, LinearMap.comp_apply]

private theorem fl_grade {n : ℤ} (hf : IsDgModHomDeg k A M N n f)
    (p : ℕ) {Y : A.Obj} {i : ℤ} {u : L M p Y} (hu : u ∈ LG M p Y i) :
    FL f p Y u ∈ LG N p Y (n + i) := by
  induction p generalizing Y i with
  | zero => exact hf.1 Y i u hu
  | succ p ih =>
    refine j_grade_map (FL f (p + 1) Y) _ ?_ u hu
    intro Z r v a hv ha
    rw [fl_j]
    have h := j_grade (ih hv) ha
    rwa [show n + r + (i - r + 1) - 1 = n + i by omega] at h

private theorem f_grade {n : ℤ} (hf : IsDgModHomDeg k A M N n f)
    {X : A.Obj} {i : ℤ} {x : B M X} (hx : x ∈ G M X i) :
    F f X x ∈ G N X (n + i) := by
  refine b_grade_map (F f X) _ ?_ x hx
  intro p Y r u a hu ha
  rw [f_b]
  have h := b_grade (fl_grade hf p hu) ha
  rwa [show n + r + (i - r) = n + i by omega] at h

private theorem f_act {X Y : A.Obj} (x : B M Y) (a : (A.Hom X Y).carrier) :
    F f X (barAct k A M x a) = barAct k A N (F f Y x) a := by
  refine eq_on_b ((F f X).comp ((barAct k A M).flip a))
    (((barAct k A N).flip a).comp (F f Y)) ?_ x
  intro p Z u c
  change F f X (barAct k A M (b u c) a) = barAct k A N (F f Y (b u c)) a
  simp only [f_b, act_b]

private theorem fl_parity {n : ℤ} (hf : IsDgModHomDeg k A M N n f)
    (p : ℕ) {Y : A.Obj} (u : L M p Y) :
    PL N p Y (FL f p Y u) = (n.negOnePow : ℤ) • FL f p Y (PL M p Y u) := by
  letI : DirectSum.Decomposition (LG M p Y) := (left_internal p Y).chooseDecomposition
  exact graded_parity (LG M p Y) (LG N p Y) (PL M p Y) (PL N p Y) (FL f p Y) n
    (fun _ _ => pl_grade) (fun _ _ => pl_grade) (fun _ _ => fl_grade hf p) u

private theorem fl_diff {n : ℤ} (hf : IsDgModHomDeg k A M N n f)
    (p : ℕ) {Y : A.Obj} (u : L M p Y) :
    DL N p Y (FL f p Y u) - (n.negOnePow : ℤ) • FL f p Y (DL M p Y u) =
      FL (dgHomD k A M N n f) p Y u := by
  induction p generalizing Y with
  | zero => rfl
  | succ p ih =>
    refine eq_on_j ((DL N (p + 1) Y).comp (FL f (p + 1) Y) -
      (n.negOnePow : ℤ) • (FL f (p + 1) Y).comp (DL M (p + 1) Y))
      (FL (dgHomD k A M N n f) (p + 1) Y) ?_ u
    intro Z v a
    change DL N (p + 1) Y (FL f (p + 1) Y (j v a)) -
      (n.negOnePow : ℤ) • FL f (p + 1) Y (DL M (p + 1) Y (j v a)) =
      FL (dgHomD k A M N n f) (p + 1) Y (j v a)
    simp only [fl_j, dl_j, map_sub, fl_parity hf, j_zsmul, smul_sub]
    rw [← ih v, j_sub, j_zsmul]
    abel

private theorem fl_mu {n : ℤ} (hf : IsDgModHomDeg k A M N n f)
    (p : ℕ) {Y : A.Obj} (u : L M (p + 1) Y) :
    μ N p Y (FL f (p + 1) Y u) = (n.negOnePow : ℤ) • FL f p Y (μ M p Y u) := by
  induction p generalizing Y with
  | zero =>
    refine eq_on_j ((μ N 0 Y).comp (FL f 1 Y))
      ((n.negOnePow : ℤ) • (FL f 0 Y).comp (μ M 0 Y)) ?_ u
    intro Z v a
    change μ N 0 Y (FL f 1 Y (j v a)) = (n.negOnePow : ℤ) • FL f 0 Y (μ M 0 Y (j v a))
    rw [fl_j, mu_j₀, mu_j₀, fl_parity hf 0]
    let w : (M.obj Z).carrier := PL M 0 Z v
    change N.act ((n.negOnePow : ℤ) • f Z w) a =
      (n.negOnePow : ℤ) • f Y (M.act w a)
    rw [hf.2]
    simp
  | succ p ih =>
    refine eq_on_j ((μ N (p + 1) Y).comp (FL f (p + 2) Y))
      ((n.negOnePow : ℤ) • (FL f (p + 1) Y).comp (μ M (p + 1) Y)) ?_ u
    intro Z v a
    refine eq_on_j (((μ N (p + 1) Y).comp (FL f (p + 2) Y)).comp ((j (p := p + 1)).flip a))
      (((n.negOnePow : ℤ) • (FL f (p + 1) Y).comp (μ M (p + 1) Y)).comp
        ((j (p := p + 1)).flip a)) ?_ v
    intro W w c
    change μ N (p + 1) Y (FL f (p + 2) Y (j (j w c) a)) =
      (n.negOnePow : ℤ) • FL f (p + 1) Y (μ M (p + 1) Y (j (j w c) a))
    have h := ih (j w c)
    rw [fl_j] at h
    simp only [fl_j, mu_j, map_sub, h, fl_parity hf, j_zsmul, smul_sub]

private theorem f_di {n : ℤ} (hf : IsDgModHomDeg k A M N n f) {X : A.Obj} (x : B M X) :
    DI N X (F f X x) - (n.negOnePow : ℤ) • F f X (DI M X x) =
      F (dgHomD k A M N n f) X x := by
  refine eq_on_b ((DI N X).comp (F f X) - (n.negOnePow : ℤ) • (F f X).comp (DI M X))
    (F (dgHomD k A M N n f) X) ?_ x
  intro p Y u a
  change DI N X (F f X (b u a)) - (n.negOnePow : ℤ) • F f X (DI M X (b u a)) =
    F (dgHomD k A M N n f) X (b u a)
  simp only [f_b, di_b, map_add, fl_parity hf, b_zsmul, smul_add]
  rw [← fl_diff hf p u, b_sub, b_zsmul]
  abel

private theorem f_db {n : ℤ} (hf : IsDgModHomDeg k A M N n f) {X : A.Obj} (x : B M X) :
    DB N X (F f X x) = (n.negOnePow : ℤ) • F f X (DB M X x) := by
  refine eq_on_b ((DB N X).comp (F f X)) ((n.negOnePow : ℤ) • (F f X).comp (DB M X)) ?_ x
  intro p Y u a
  cases p with
  | zero =>
    change DB N X (F f X (b u a)) = (n.negOnePow : ℤ) • F f X (DB M X (b u a))
    simp only [f_b, db_b₀, map_zero, smul_zero]
  | succ p =>
    refine eq_on_j (((DB N X).comp (F f X)).comp ((b (p := p + 1)).flip a))
      (((n.negOnePow : ℤ) • (F f X).comp (DB M X)).comp ((b (p := p + 1)).flip a)) ?_ u
    intro Z v c
    change DB N X (F f X (b (j v c) a)) = (n.negOnePow : ℤ) • F f X (DB M X (b (j v c) a))
    have h := fl_mu hf p (j v c)
    rw [fl_j] at h
    simp only [f_b, fl_j, db_b, map_sub, fl_parity hf, h, b_zsmul, smul_sub]

private theorem f_diff {n : ℤ} (hf : IsDgModHomDeg k A M N n f) (X : A.Obj) :
    (D N X).comp (F f X) - (n.negOnePow : ℤ) • (F f X).comp (D M X) =
      F (dgHomD k A M N n f) X := by
  apply LinearMap.ext
  intro x
  change D N X (F f X x) - (n.negOnePow : ℤ) • F f X (D M X x) =
    F (dgHomD k A M N n f) X x
  simp only [d_apply, map_add, smul_add, f_db hf]
  rw [← f_di hf x]
  abel

private theorem aug_natural {n : ℤ} (hf : IsDgModHomDeg k A M N n f) (X : A.Obj) :
    (f X).comp (ε M X) = (ε N X).comp (F f X) := by
  apply b_ext
  intro p Y u a
  simp only [LinearMap.comp_apply, f_b]
  cases p with
  | zero =>
    simp only [aug_b₀, fl₀]
    exact hf.2 u a
  | succ p => simp only [aug_b, map_zero]

theorem result : type_of% @OMA.S_mo_240385.main := by
  intro k _ A
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M
    exact ⟨bar_internal M, fun _ _ _ => d_grade, fun _ => d_sq,
      fun h₁ h₂ => act_grade h₁ h₂, act_id, act_assoc, fun h => d_act h⟩
  · intro M
    exact ⟨aug_act, quasi M⟩
  · exact ⟨fun _ _ _ _ _ => f_add _ _, fun _ _ _ _ _ => f_smul _ _, f_id,
      fun _ _ _ _ _ _ => f_comp _ _,
      fun _ _ _ _ hf => ⟨fun _ _ _ => f_grade hf, f_act, f_diff hf⟩⟩
  · exact fun _ _ _ _ hf => aug_natural hf


end
end OMA.BarProof

theorem OMA.solution : type_of% @OMA.S_mo_240385.main :=
  OMA.BarProof.result
