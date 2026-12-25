import OMAStatements.S_mo_383306
import Mathlib

open CategoryTheory Opposite OMA.S_mo_383306 Limits

namespace Aux383306

universe w u

/-! ### Rings -/

lemma one_add_pow_sq {A : Type*} [CommRing A] (a d : A) (hd : d * d = 0) (m : ℕ) :
    (a + d) ^ (m + 1) = a ^ (m + 1) + (m + 1 : ℕ) * a ^ m * d := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination ((m : A) + 1) * a ^ m * hd

lemma unit_add {A : Type*} [CommRing A] {a d : A} (ha : IsUnit a) (hd : d * d = 0) :
    IsUnit (a + d) := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  refine IsUnit.of_mul_eq_one (b - b * b * d) ?_
  linear_combination hb * (1 - b * d) - b * b * hd

lemma inj_step {A B : Type*} [CommRing A] [CommRing B] (p : A →+* B)
    (hp : ∀ x y, p x = 0 → p y = 0 → x * y = 0) {l : ℕ} (h0 : 0 < l) (hl : IsUnit (l : A)) {x : A}
    (h1 : p x = 1) (hx : x ^ l = 1) : x = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have hd : p (x - 1) = 0 := by rw [map_sub, h1, map_one, sub_self]
  have := one_add_pow_sq 1 (x - 1) (hp _ _ hd hd) m
  rw [add_sub_cancel, hx, one_pow, one_pow, mul_one, left_eq_add] at this
  exact sub_eq_zero.1 ((hl.mul_right_eq_zero).1 this)

lemma root_step {A B : Type*} [CommRing A] [CommRing B] (p : A →+* B)
    (hp : ∀ x y, p x = 0 → p y = 0 → x * y = 0) (hs : Function.Surjective p)
    {l : ℕ} (h0 : 0 < l) (hl : IsUnit (l : A)) {u : A} (hu : IsUnit u) {y : B}
    (hy : y ^ l = p u) : ∃ x, p x = y ∧ x ^ l = u := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  obtain ⟨a, rfl⟩ := hs y
  have hd : p (a ^ (m + 1) - u) = 0 := by rw [map_sub, map_pow, hy, sub_self]
  have hdd := hp _ _ hd hd
  have ha : IsUnit (a ^ (m + 1)) := by
    have := unit_add hu hdd
    rwa [add_sub_cancel] at this
  have ham : IsUnit (((m + 1 : ℕ) : A) * a ^ m) := hl.mul (isUnit_of_dvd_unit ⟨a, pow_succ a m⟩ ha)
  obtain ⟨t, ht⟩ := ham.exists_right_inv
  refine ⟨a + -(t * (a ^ (m + 1) - u)), ?_, ?_⟩
  · rw [map_add, map_neg, map_mul, hd, mul_zero, neg_zero, add_zero]
  · rw [one_add_pow_sq _ _ (by linear_combination t * t * hdd)]
    linear_combination (-(a ^ (m + 1) - u)) * ht

lemma unit_step {A B : Type*} [CommRing A] [CommRing B] (p : A →+* B)
    (hp : ∀ x y, p x = 0 → p y = 0 → x * y = 0) (hs : Function.Surjective p) {y : B}
    (hy : IsUnit y) : ∃ x, p x = y ∧ IsUnit x := by
  obtain ⟨a, rfl⟩ := hs y
  obtain ⟨b, hb⟩ := hy.exists_right_inv
  obtain ⟨b, rfl⟩ := hs b
  have hd : p (a * b - 1) = 0 := by rw [map_sub, map_mul, hb, map_one, sub_self]
  have := unit_add isUnit_one (hp _ _ hd hd)
  rw [add_sub_cancel] at this
  exact ⟨a, rfl, isUnit_of_mul_isUnit_left this⟩

/-! ### The limit -/

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} (X : FormalCompletion J)

/-- the transition map on sections -/
abbrev pU (n : ℕ) (U : Cᵒᵖ) : (X.R (n + 1)).obj.obj U →+* (X.R n).obj.obj U :=
  ((X.p n).hom.app U).hom

abbrev qU (n : ℕ) (U : Cᵒᵖ) : X.O.obj.obj U →+* (X.R n).obj.obj U := ((X.q n).hom.app U).hom

lemma qp (n U x) : pU X n U (qU X (n + 1) U x) = qU X n U x := X.q_p n U x

lemma sep (U) {x y : X.O.obj.obj U} (h : ∀ n, qU X n U x = qU X n U y) : x = y := by
  obtain ⟨z, -, hz⟩ := X.limit U (fun n => qU X n U y) (fun n => qp X n U y)
  rw [hz x h, hz y fun _ => rfl]

lemma dep (U) (P : ∀ n, (X.R n).obj.obj U → Prop) (x : (X.R 0).obj.obj U) (h0 : P 0 x)
    (hs : ∀ n y, P n y → ∃ z, pU X n U z = y ∧ P (n + 1) z) :
    ∃ y, qU X 0 U y = x ∧ ∀ n, P n (qU X n U y) := by
  choose! g hg using hs
  let s : ∀ n, {y // P n y} := fun n =>
    Nat.rec (motive := fun n => {y // P n y}) ⟨x, h0⟩ (fun n y => ⟨g n y.1, (hg n y.1 y.2).2⟩) n
  obtain ⟨y, hy, -⟩ := X.limit U (fun n => (s n).1) (fun n => (hg n (s n).1 (s n).2).1)
  refine ⟨y, hy 0, fun n => ?_⟩
  have : qU X n U y = (s n).1 := hy n
  rw [this]
  exact (s n).2

lemma isUnit_of_q (U) {y : X.O.obj.obj U} (h : ∀ n, IsUnit (qU X n U y)) : IsUnit y := by
  choose z hz using fun n => (h n).exists_right_inv
  obtain ⟨w, hw, -⟩ := X.limit U z (fun n => by
    have h1 := congrArg (pU X n U) (hz (n + 1))
    rw [map_mul, qp, map_one] at h1
    exact (h n).mul_left_cancel (h1.trans (hz n).symm))
  refine IsUnit.of_mul_eq_one w (sep X U fun n => ?_)
  rw [map_mul, map_one]
  exact (congrArg _ (hw n)).trans (hz n)

variable {l : ℕ} (h0 : 0 < l) (hl : ∀ U, IsUnit (l : X.O.obj.obj U))

include hl in
lemma l_unit (n U) : IsUnit (l : (X.R n).obj.obj U) := by
  have := (hl U).map (qU X n U)
  rwa [map_natCast] at this

include h0 hl in
lemma root_inj (U) {x : X.O.obj.obj U} (h1 : qU X 0 U x = 1) (hx : x ^ l = 1) : x = 1 := by
  refine sep X U fun n => ?_
  rw [map_one]
  induction n with
  | zero => exact h1
  | succ n ih =>
    refine inj_step (pU X n U) (X.square_zero n U) h0 (l_unit X hl _ U) ?_ ?_
    · rw [qp, ih]
    · rw [← map_pow, hx, map_one]

/-- the transition maps are surjective on `V` -/
def Good (V : C) : Prop := ∀ n, Function.Surjective ((X.p n).hom.app (op V))

include h0 hl in
lemma root_ex (V : C) (hV : Good X V) {u : X.O.obj.obj (op V)} (hu : IsUnit u)
    (h1 : qU X 0 _ u = 1) : ∃ y, qU X 0 _ y = 1 ∧ y ^ l = u := by
  obtain ⟨y, hy0, hy⟩ := dep X (op V) (fun n y => y ^ l = qU X n _ u) 1
    (by rw [one_pow, h1]) (fun n y hy => by
      refine root_step (pU X n (op V)) (X.square_zero n _) (hV n) h0 (l_unit X hl _ _)
        (hu.map (qU X (n + 1) (op V))) ?_
      rw [hy, qp])
  exact ⟨y, hy0, sep X _ fun n => by rw [map_pow, hy n]⟩

lemma unit_ex (V : C) (hV : Good X V) {u : (X.R 0).obj.obj (op V)} (hu : IsUnit u) :
    ∃ y, qU X 0 _ y = u ∧ IsUnit y := by
  obtain ⟨y, hy0, hy⟩ := dep X (op V) (fun n y => IsUnit y) u hu
    (fun n y hy => unit_step (pU X n (op V)) (X.square_zero n _) (hV n) hy)
  exact ⟨y, hy0, isUnit_of_q X _ hy⟩

/-! ### Sheaves -/

lemma smul_app (F : Sheaf J AddCommGrpCat.{u}) (l : ℕ) (U) (x : F.obj.obj U) :
    (l • 𝟙 F : F ⟶ F).hom.app U x = l • x := by
  induction l with
  | zero => rw [zero_smul, zero_smul]; rfl
  | succ l ih =>
    rw [succ_nsmul, succ_nsmul, ← ih]
    rfl

/-- a section of `O^*` as a unit -/
def val {R : Sheaf J CommRingCat.{u}} {U} (x : (Gm R).obj.obj U) : (R.obj.obj U)ˣ :=
  Additive.toMul (α := (R.obj.obj U)ˣ) x

def mkU {R : Sheaf J CommRingCat.{u}} {U} (x : (R.obj.obj U)ˣ) : (Gm R).obj.obj U :=
  Additive.ofMul x

lemma val_nsmul {R : Sheaf J CommRingCat.{u}} {U} (n : ℕ) (x : (Gm R).obj.obj U) :
    val (n • x) = val x ^ n := rfl

lemma val_inj {R : Sheaf J CommRingCat.{u}} {U} {x y : (Gm R).obj.obj U}
    (h : (val x : R.obj.obj U) = val y) : x = y := Units.ext h

lemma val_restr {U} (x : (Gm X.O).obj.obj U) :
    (val ((restr X).hom.app U x) : (X.R 0).obj.obj U) = qU X 0 U (val x) := rfl

instance : Sheaf.IsLocallySurjective (restr X) where
  imageSieve_mem {U} s := by
    obtain ⟨S, hS, hg⟩ := X.basis U
    refine J.superset_covering ?_ hS
    intro V f hf
    obtain ⟨y, hy, hyu⟩ := unit_ex X V (hg V f hf)
      (val (R := X.R 0) ((Gm (X.R 0)).obj.map f.op s)).isUnit
    exact ⟨mkU hyu.unit, val_inj hy⟩

noncomputable abbrev S : ShortComplex (Sheaf J AddCommGrpCat.{u}) :=
  ShortComplex.mk (kernel.ι (restr X)) (restr X) (kernel.condition _)

lemma S_exact : (S X).ShortExact := by
  haveI : Epi (restr X) := inferInstance
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (restr X)) inferInstance this

lemma lift_ker (V) (t : (Gm X.O).obj.obj V) (ht : (restr X).hom.app V t = 0) :
    ∃ s : (kernel (restr X)).obj.obj V, (kernel.ι (restr X)).hom.app V s = t := by
  let G : Sheaf J AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
    sheafToPresheaf J _ ⋙ (evaluation _ _).obj V
  have hl := isLimitForkMapOfIsLimit' G (kernel.condition (restr X)) (kernelIsKernel (restr X))
  have h := (ShortComplex.mk (G.map (kernel.ι (restr X))) (G.map (restr X))
    (by rw [← G.map_comp, kernel.condition, G.map_zero])).exact_of_f_is_kernel hl
  exact (ShortComplex.ab_exact_iff _).1 h t ht

lemma ker_inj (V) {s t : (kernel (restr X)).obj.obj V}
    (h : (kernel.ι (restr X)).hom.app V s = (kernel.ι (restr X)).hom.app V t) : s = t := by
  let G : Sheaf J AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
    sheafToPresheaf J _ ⋙ (evaluation _ _).obj V
  haveI : Mono (G.map (kernel.ι (restr X))) := inferInstance
  exact (AddCommGrpCat.mono_iff_injective _).1 this h

lemma ker_restr (V) (s : (kernel (restr X)).obj.obj V) :
    (restr X).hom.app V ((kernel.ι (restr X)).hom.app V s) = 0 := by
  have := congrArg (fun f => f.hom.app V s) (kernel.condition (restr X))
  exact this

include h0 hl in
lemma mul_iso : IsIso (l • 𝟙 (kernel (restr X)) : kernel (restr X) ⟶ kernel (restr X)) := by
  set K := kernel (restr X)
  haveI : Sheaf.IsLocallySurjective (l • 𝟙 K : K ⟶ K) := by
    constructor
    intro U s
    obtain ⟨T, hT, hg⟩ := X.basis U
    refine J.superset_covering ?_ hT
    intro V f hf
    let s' : K.obj.obj (op V) := K.obj.map f.op s
    let u : (Gm X.O).obj.obj (op V) := (kernel.ι (restr X)).hom.app _ s'
    have hu : (restr X).hom.app _ u = 0 := ker_restr X _ s'
    have hu1 : qU X 0 _ (val u : X.O.obj.obj (op V)) = 1 := by
      rw [← val_restr, hu]; rfl
    obtain ⟨y, hy0, hy⟩ := root_ex X h0 hl V (hg V f hf) (val u).isUnit hu1
    have hyu : IsUnit y := by
      rw [← isUnit_pow_iff h0.ne', hy]
      exact (val u).isUnit
    obtain ⟨t, ht⟩ := lift_ker X (op V) (mkU hyu.unit) (val_inj hy0)
    refine ⟨t, ?_⟩
    have h1 : (l • 𝟙 K : K ⟶ K).hom.app (op V) t = s' := by
      rw [smul_app]
      refine ker_inj X _ ?_
      rw [map_nsmul, ht]
      exact val_inj hy
    exact h1
  haveI : Epi (l • 𝟙 K : K ⟶ K) := inferInstance
  haveI : Mono (l • 𝟙 K : K ⟶ K) := by
    haveI : ∀ V, Mono ((l • 𝟙 K : K ⟶ K).hom.app V) := by
      intro V
      rw [AddCommGrpCat.mono_iff_injective, injective_iff_map_eq_zero]
      intro s hs
      have hs' : l • s = 0 := (smul_app K l V s).symm.trans hs
      refine ker_inj X _ ?_
      rw [map_zero]
      have h1 := congrArg (fun r => (kernel.ι (restr X)).hom.app V r) hs'
      simp only [map_nsmul, map_zero] at h1
      refine val_inj ?_
      refine root_inj X h0 hl V ?_ ?_
      · rw [← val_restr, ker_restr]; rfl
      · have h2 := congrArg (fun r => (val r : X.O.obj.obj V)) h1
        exact h2
    haveI : Mono (l • 𝟙 K : K ⟶ K).hom := NatTrans.mono_of_mono_app _
    exact (sheafToPresheaf J _).mono_of_mono_map this
  exact isIso_of_mono_of_epi _

/-! ### Ext groups -/

section ext

variable {D : Type*} [Category D] [Abelian D] [HasExt.{w} D]

open Abelian

lemma mk0_smul (l : ℕ) (K : D) : Ext.mk₀ (l • 𝟙 K) = l • Ext.mk₀ (𝟙 K) := by
  induction l with
  | zero => rw [zero_smul, zero_smul, Ext.mk₀_zero]
  | succ l ih => rw [succ_nsmul, succ_nsmul, Ext.mk₀_add, ih]

lemma comp_l (l : ℕ) (Q K : D) (n : ℕ) (a : Ext Q K n) :
    a.comp (Ext.mk₀ (l • 𝟙 K)) (add_zero n) = l • a := by
  rw [mk0_smul]
  have := map_nsmul ((Ext.bilinearComp Q K K n 0 n (add_zero n)) a) l (Ext.mk₀ (𝟙 K))
  exact this.trans (congrArg _ (Ext.comp_mk₀_id a))

lemma l_comp (l : ℕ) (Q K : D) (n : ℕ) (a : Ext Q K n) :
    (Ext.mk₀ (l • 𝟙 Q)).comp a (zero_add n) = l • a := by
  rw [mk0_smul]
  have := map_nsmul ((Ext.bilinearComp Q Q K 0 n n (zero_add n)).flip a) l (Ext.mk₀ (𝟙 Q))
  exact this.trans (congrArg _ (Ext.mk₀_id_comp a))

lemma l_bij (l : ℕ) (Q K : D) (n : ℕ) (hK : IsIso (l • 𝟙 K)) :
    Function.Bijective (fun a : Ext Q K n => l • a) := by
  have h1 : ∀ a : Ext Q K n, l • a = a.comp (Ext.mk₀ (l • 𝟙 K)) (add_zero n) :=
    fun a => (comp_l l Q K n a).symm
  constructor
  · intro a b hab
    have hab' : l • a = l • b := hab
    rw [h1, h1] at hab'
    have := congrArg (fun c => c.comp (Ext.mk₀ (inv (l • 𝟙 K))) (add_zero n)) hab'
    simpa [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀] using this
  · intro a
    refine ⟨a.comp (Ext.mk₀ (inv (l • 𝟙 K))) (add_zero n), ?_⟩
    change l • _ = a
    rw [h1, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, IsIso.inv_hom_id,
      Ext.comp_mk₀_id]

variable {S : ShortComplex D} (hS : S.ShortExact) (l : ℕ) (hK : IsIso (l • 𝟙 S.X₁)) (Q : D)

include hS in
lemma ex2 (n : ℕ) (x : Ext Q S.X₂ n) (hx : x.comp (Ext.mk₀ S.g) (add_zero n) = 0) :
    ∃ y : Ext Q S.X₁ n, y.comp (Ext.mk₀ S.f) (add_zero n) = x :=
  Ext.covariant_sequence_exact₂ Q hS x hx

include hS in
lemma ex3 (n : ℕ) (x : Ext Q S.X₃ n) (hx : x.comp hS.extClass rfl = 0) :
    ∃ y : Ext Q S.X₂ n, y.comp (Ext.mk₀ S.g) (add_zero n) = x :=
  Ext.covariant_sequence_exact₃ Q hS x rfl hx

lemma smul_comp' {A B E : D} {a b c : ℕ} (h : a + b = c) (l : ℕ) (x : Ext A B a) (y : Ext B E b) :
    (l • x).comp y h = l • x.comp y h :=
  map_nsmul ((Ext.bilinearComp A B E a b c h).flip y) l x

lemma sub_comp' {A B E : D} {a b c : ℕ} (h : a + b = c) (x x' : Ext A B a) (y : Ext B E b) :
    (x - x').comp y h = x.comp y h - x'.comp y h :=
  map_sub ((Ext.bilinearComp A B E a b c h).flip y) x x'

lemma f_g (n : ℕ) (y : Ext Q S.X₁ n) :
    (y.comp (Ext.mk₀ S.f) (add_zero n)).comp (Ext.mk₀ S.g) (add_zero n) = 0 := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, S.zero, Ext.mk₀_zero, Ext.comp_zero]

include hS hK in
lemma bij (hQ : l • 𝟙 Q = 0) (n : ℕ) :
    Function.Bijective ((Ext.mk₀ S.g).postcomp Q (add_zero n) :
      Ext Q S.X₂ n →+ Ext Q S.X₃ n) := by
  have hz : ∀ m (a : Ext Q S.X₁ m), a = 0 := fun m a => by
    refine (l_bij l Q S.X₁ m hK).1 ?_
    change l • a = l • 0
    rw [← l_comp, hQ, Ext.mk₀_zero, Ext.zero_comp, smul_zero]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := ex2 hS Q n x hx
    rw [hz n y, Ext.zero_comp]
  · intro x
    exact ex3 hS Q n x (hz _ _)

include hS hK in
lemma tors (n : ℕ) (z : Ext Q S.X₃ n) (hz : l • z = 0) :
    ∃ w : Ext Q S.X₂ n, l • w = 0 ∧ w.comp (Ext.mk₀ S.g) (add_zero n) = z := by
  have h1 : z.comp hS.extClass rfl = 0 := by
    refine (l_bij l Q S.X₁ (n + 1) hK).1 ?_
    change l • _ = l • _
    rw [← smul_comp', hz, Ext.zero_comp, smul_zero]
  obtain ⟨w, hw⟩ := ex3 hS Q n z h1
  obtain ⟨k, hk⟩ := ex2 hS Q n (l • w) (by rw [smul_comp', hw, hz])
  obtain ⟨k, rfl⟩ := (l_bij l Q S.X₁ n hK).2 k
  refine ⟨w - k.comp (Ext.mk₀ S.f) (add_zero n), ?_, ?_⟩
  · rw [smul_sub, ← hk]
    change (l • k).comp _ _ - _ = 0
    rw [smul_comp', sub_self]
  · rw [sub_comp', f_g, hw, sub_zero]

include hS hK in
lemma modl (n : ℕ) (x : Ext Q S.X₂ n) (z : Ext Q S.X₃ n)
    (h : x.comp (Ext.mk₀ S.g) (add_zero n) = l • z) : ∃ w, x = l • w := by
  have h1 : z.comp hS.extClass rfl = 0 := by
    refine (l_bij l Q S.X₁ (n + 1) hK).1 ?_
    change l • _ = l • _
    rw [← smul_comp', ← h, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero,
      smul_zero]
  obtain ⟨w, hw⟩ := ex3 hS Q n z h1
  obtain ⟨k, hk⟩ := ex2 hS Q n (x - l • w) (by rw [sub_comp', smul_comp', hw, h, sub_self])
  obtain ⟨k, rfl⟩ := (l_bij l Q S.X₁ n hK).2 k
  refine ⟨w + k.comp (Ext.mk₀ S.f) (add_zero n), ?_⟩
  rw [smul_add, ← smul_comp']
  exact (sub_eq_iff_eq_add'.1 hk.symm)

end ext

end Aux383306

theorem OMA.solution : type_of% @OMA.S_mo_383306.main := by
  intro C _ J _ X l h0 hl
  have hS := Aux383306.S_exact X
  have hK := Aux383306.mul_iso X h0 hl
  refine ⟨fun Q hQ n => Aux383306.bij hS l hK Q hQ n, fun n => ⟨fun z hz => ?_, ?_⟩⟩
  · exact Aux383306.tors hS l hK _ n z hz
  · rintro x ⟨z, hz⟩
    exact Aux383306.modl hS l hK _ n x z hz
