import OMAStatements.S_mo_159363
open OMA.S_mo_159363
noncomputable section
namespace Ringel
variable {K : Type} [Field K] {n : ℕ}
abbrev A (K : Type) [Field K] (n : ℕ) := upperTri K n
abbrev L (K : Type) [Field K] (i : Fin n) := A K n ⧸ diagIdeal K n i
def u (K : Type) [Field K] (i : Fin n) : L K i := (diagIdeal K n i).mkQ 1

lemma nz (i : Fin n) : u K i ≠ 0 := by
  intro h
  have hh : (1 : Matrix (Fin n) (Fin n) K) i i = 0 :=
    (Submodule.Quotient.mk_eq_zero (diagIdeal K n i)).mp h
  simp at hh

lemma gen (i : Fin n) (a : A K n) : a • u K i = a.val i i • u K i := by
  rw [← algebraMap_smul (A K n) (a.val i i)]
  unfold u
  rw [← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  apply (Submodule.Quotient.eq (diagIdeal K n i)).mpr
  change a.val i i - (algebraMap K (Matrix (Fin n) (Fin n) K) (a.val i i)) i i = 0
  simp [Algebra.algebraMap_eq_smul_one]

lemma spans (i : Fin n) (x : L K i) : ∃ c : K, c • u K i = x := by
  obtain ⟨a,rfl⟩ := (diagIdeal K n i).mkQ_surjective x
  exact ⟨a.val i i, by rw [← gen]; unfold u; rw [← map_smul, smul_eq_mul, mul_one]⟩

lemma act (i : Fin n) (a : A K n) (x : L K i) : a • x = a.val i i • x := by
  obtain ⟨c,rfl⟩ := spans i x
  rw [smul_comm a c, gen, smul_comm c]

set_option maxHeartbeats 800000 in
def coord (i : Fin n) : K ≃ₗ[K] L K i := by
  let f : K →ₗ[K] L K i := LinearMap.id.smulRight (u K i)
  have hf : Function.Bijective f := by
    refine ⟨?_, spans i⟩
    intro x y h
    change x • u K i = y • u K i at h
    exact smul_left_injective K (nz (K := K) i) h
  exact LinearEquiv.ofBijective f hf

def unitM (K : Type) [Field K] (i j : Fin n) (h : i ≤ j) : A K n :=
  ⟨Matrix.single i j 1, by
    intro x y hy
    simp only [Matrix.single_apply]
    split
    · grind
    · rfl⟩

def last (h : 0 < n) : Fin n := ⟨n-1, by omega⟩

abbrev I (K : Type) [Field K] (h : 0 < n) (k : Fin n) := A K n ⧸ colIdeal K h k
abbrev T (K : Type) [Field K] (h : 0 < n) := ∀ k, I K h k
local instance tsmul (h : 0 < n) : SMul (A K n) (T K h) := ⟨fun a x k => a • x k⟩

def v (K : Type) [Field K] (h : 0 < n) (k : Fin n) : T K h :=
  LinearMap.single (R := A K n) (φ := I K h) k ((colIdeal K h k).mkQ 1)

lemma extT (h : 0 < n) {i : Fin n} {f g : T K h →ₗ[A K n] L K i}
    (he : ∀ k, f (v K h k) = g (v K h k)) : f = g := by
  apply LinearMap.ext
  intro x
  rw [← LinearMap.sum_single_apply (I K h) x, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨a,ha⟩ := (colIdeal K h k).mkQ_surjective (x k)
  rw [← ha]
  have e : a • v K h k = Pi.single k ((colIdeal K h k).mkQ a) := by
    unfold v
    rw [← map_smul, ← map_smul, smul_eq_mul, mul_one, LinearMap.single_apply]
  rw [← e, map_smul, map_smul, he]

def topMap (K : Type) [Field K] (h : 0 < n) (k : Fin n) (y : L K (last h)) :
    I K h k →ₗ[A K n] L K (last h) :=
  (colIdeal K h k).liftQ (LinearMap.id.smulRight y) (by
    intro a ha
    change a • y = 0
    rw [act, show a.val (last h) (last h) = 0 from ha (last h) (by change k.val ≤ n-1; omega), zero_smul])

def p (K : Type) [Field K] (h : 0 < n) (k : Fin n) (y : L K (last h)) :
    T K h →ₗ[A K n] L K (last h) :=
  (topMap K h k y).comp (LinearMap.proj k)

lemma pv (h : 0 < n) (k : Fin n) (y : L K (last h)) : p K h k y (v K h k) = y := by
  simp [p, v, topMap, Submodule.mkQ_apply, Submodule.liftQ_apply]

lemma bigdim (h : 0 < n) : Module.finrank K (T K h →ₗ[A K n] L K (last h)) = n := by
  let e : (T K h →ₗ[A K n] L K (last h)) →ₗ[K] (Fin n → L K (last h)) :=
    { toFun := fun f k => f (v K h k)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have he : Function.Bijective e := by
    refine ⟨fun f g eq => extT h (congrFun eq), ?_⟩
    intro y
    refine ⟨∑ k, p K h k (y k), ?_⟩
    funext j
    change (∑ k, p K h k (y k)) (v K h j) = y j
    rw [LinearMap.sum_apply, Finset.sum_eq_single j, pv]
    · intro k _ hkj
      simp [p, v, Pi.single_eq_of_ne hkj]
    · simp
  let d := LinearEquiv.piCongrRight (fun _ : Fin n => (coord (K := K) (last h)).symm)
  rw [(LinearEquiv.ofBijective e he).finrank_eq, d.finrank_eq, Module.finrank_pi, Fintype.card_fin]

lemma vanish (h : 0 < n) (i : Fin n) (hi : i.val + 1 < n) :
    Subsingleton (T K h →ₗ[A K n] L K i) := by
  let a := unitM K i i le_rfl
  have ha : a.val i i = 1 := by simp [a, unitM]
  have kill (f : T K h →ₗ[A K n] L K i) (k : Fin n) : f (v K h k) = 0 := by
    have mem : a ∈ colIdeal K h k := by
      intro j _
      have ne : i ≠ last h := by
        intro e
        have : i.val = n-1 := congrArg Fin.val e
        omega
      change Matrix.single i i (1 : K) j (last h) = 0
      simp [ne]
    have hz : a • v K h k = 0 := by
      unfold v
      rw [← map_smul, ← map_smul, smul_eq_mul, mul_one,
        show (colIdeal K h k).mkQ a = 0 from (Submodule.Quotient.mk_eq_zero _).mpr mem, map_zero]
    have eq := f.map_smul a (v K h k)
    rw [hz, map_zero, act, ha, one_smul] at eq
    exact eq.symm
  exact ⟨fun f g => extT h fun k => (kill f k).trans (kill g k).symm⟩

set_option maxHeartbeats 800000 in
lemma invariant (h : 0 < n) (hn : 2 ≤ n) :
    ∃ W : Submodule K (T K h →ₗ[A K n] L K (last h)),
      W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∀ (g : T K h →ₗ[A K n] T K h), ∀ f ∈ W, f.comp g ∈ W := by
  let z : Fin n := ⟨0,h⟩
  let l := last h
  have zl : z < l := by change 0 < n-1; omega
  let a := unitM K z l zl.le
  let W : Submodule K (T K h →ₗ[A K n] L K l) :=
    { carrier := {f | ∀ x : T K h, a • x = 0 → f x = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {f g} hf hg x hx => by simp [hf x hx, hg x hx]
      smul_mem' := fun c f hf x hx => by simp [hf x hx] }
  have good : p K h z (u K l) ∈ W := by
    intro x hx
    have hz : a • x z = 0 := congrFun hx z
    obtain ⟨b,hb⟩ := (colIdeal K h z).mkQ_surjective (x z)
    rw [← hb, ← map_smul, smul_eq_mul] at hz
    have hm := (Submodule.Quotient.mk_eq_zero (colIdeal K h z)).mp hz
    have eq : (Matrix.single z l (1 : K) * b.val) z l = 0 := hm z le_rfl
    have eb : b.val l l = 0 := by
      simpa [Matrix.mul_apply, Matrix.single_apply] using eq
    change topMap K h z (u K l) (x z) = 0
    rw [← hb]
    change b • u K l = 0
    rw [gen, eb, zero_smul]
  refine ⟨W, ?_, ?_, ?_⟩
  · intro eq
    rw [eq, Submodule.mem_bot] at good
    exact nz (K := K) l (by rw [← pv h z (u K l), good]; rfl)
  · intro eq
    have bad : p K h l (u K l) ∈ W := eq.symm ▸ Submodule.mem_top
    have mem : a ∈ colIdeal K h l := by
      intro j hj
      have ne : z ≠ j := (zl.trans_le hj).ne
      change Matrix.single z l (1 : K) j l = 0
      simp [ne]
    have hz : a • v K h l = 0 := by
      unfold v
      rw [← map_smul, ← map_smul, smul_eq_mul, mul_one,
        show (colIdeal K h l).mkQ a = 0 from (Submodule.Quotient.mk_eq_zero _).mpr mem, map_zero]
    exact nz (K := K) l ((pv h l (u K l)).symm.trans (bad _ hz))
  · intro g f hf x hx
    apply hf (g x)
    rw [← map_smul, hx, map_zero]

lemma simple (i : Fin n) : IsSimpleMod (A K n) (L K i) := by
  refine ⟨⟨u K i, 0, nz i⟩, fun U => ?_⟩
  by_cases hu : U = ⊥
  · exact Or.inl hu
  right
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
  obtain ⟨c,rfl⟩ := spans i x
  have hc : c ≠ 0 := by intro e; exact hne (by rw [e, zero_smul])
  have mem (d : K) {y : L K i} (hy : y ∈ U) : d • y ∈ U := by
    rw [← algebraMap_smul (A K n) d]
    exact U.smul_mem _ hy
  have hy := mem c⁻¹ hx
  rw [inv_smul_smul₀ hc] at hy
  apply top_unique
  intro y _
  obtain ⟨d,rfl⟩ := spans i y
  exact mem d hy

lemma distinct (i j : Fin n) (hij : i ≠ j) : ¬ Nonempty (L K i ≃ₗ[A K n] L K j) := by
  rintro ⟨e⟩
  let a := unitM K i i le_rfl
  have hi : a.val i i = 1 := by simp [a, unitM]
  have hj : a.val j j = 0 := by simp [a, unitM, hij]
  have eq := e.map_smul a (u K i)
  rw [gen, hi, one_smul, act, hj, zero_smul] at eq
  exact nz (K := K) i (e.injective (eq.trans (map_zero e).symm))

lemma reg (i : Fin n) : Module.finrank K (A K n →ₗ[A K n] L K i) = 1 := by
  rw [(LinearMap.ringLmapEquivSelf (A K n) K (L K i)).finrank_eq,
    ← (coord (K := K) i).finrank_eq, Module.finrank_self]

end Ringel
open Ringel

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_159363.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R X Y _ _ _ _ _ hs
    haveI := hs.1
    constructor
    · intro h
      obtain ⟨f,hf⟩ := exists_ne (0 : X →ₗ[R] Y)
      rcases hs.2 (LinearMap.range f) with e | e
      · exact (hf (LinearMap.range_eq_bot.mp e)).elim
      · exact ⟨f, LinearMap.range_eq_top.mp e⟩
    · rintro ⟨f,hf⟩
      obtain ⟨y,hy⟩ := exists_ne (0 : Y)
      obtain ⟨x,rfl⟩ := hf y
      exact ⟨f,0,fun e => hy (by rw [e]; rfl)⟩
  · intro R X Y Z D _ _ _ _ _ _ _ _ _ i q hi eq
    constructor
    · intro f g e
      exact LinearMap.ext fun x => hi (LinearMap.congr_fun e x)
    intro g
    constructor
    · intro hg
      have hm (x : X) : g x ∈ LinearMap.range i := by
        rw [eq]
        exact LinearMap.congr_fun hg x
      let e := LinearEquiv.ofInjective i hi
      refine ⟨e.symm.toLinearMap.comp (g.codRestrict _ hm), ?_⟩
      apply LinearMap.ext
      intro x
      exact congrArg Subtype.val (e.apply_symm_apply ⟨g x,hm x⟩)
    · rintro ⟨f,rfl⟩
      apply LinearMap.ext
      intro x
      have hm : i (f x) ∈ LinearMap.range i := ⟨_,rfl⟩
      rw [eq] at hm
      exact hm
  · intro K _ n hn
    have h : 0 < n := by omega
    exact ⟨simple, distinct, reg, vanish h, bigdim h, invariant h hn⟩
