import OMAStatements.S_mo_196215
import Mathlib
open OMA.S_mo_196215
namespace Help
noncomputable section
universe u
section
open BoundedContinuousFunction
variable (A : Type) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
def M : BanachModule A where
  carrier := ℕ →ᵇ A
def regular : BanachModule A where
  carrier := A
def w (n : ℕ) : ℝ := ((n : ℝ)+1)⁻¹
lemma wp (n : ℕ) : 0 < w n := by unfold w; positivity
lemma wl (n : ℕ) : w n ≤ 1 := inv_le_one_of_one_le₀ (by simp)
def weight : ℕ →ᵇ ℝ := mkOfDiscrete w 1 fun x y => by
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [wp x,wp y,wl x,wl y]
def diag : (ℕ →ᵇ A) →L[A] (ℕ →ᵇ A) where
  toFun x := weight • (weight • x)
  map_add' x y := by
    ext n
    change w n • (w n • (x n + y n)) = w n • (w n • x n) + w n • (w n • y n)
    rw [smul_add,smul_add]
  map_smul' a x := by
    ext n
    change w n • (w n • (a • x n)) = a • (w n • (w n • x n))
    rw [smul_comm (w n) a,smul_comm (w n) a]
  cont := by fun_prop

lemma closed (h : IsAbelianCategory (banachModCat A)) :
    IsClosed (Set.range (diag A)) := by
  let t : BanachModuleHom (M A) (M A) := ⟨diag A⟩
  have m : IsMono (banachModCat A) (X := M A) (Y := M A) t := by
    intro W u v e
    change BanachModule A at W
    change BanachModuleHom W (M A) at u v
    apply ULift.ext
    apply ContinuousLinearMap.ext
    intro x
    change (_ : ℕ →ᵇ A) = _
    ext n
    have d := congrArg (fun z : BanachModuleHom W (M A) => (show ℕ →ᵇ A from z.down x) n) e
    exact smul_right_injective A (wp n).ne' (smul_right_injective A (wp n).ne' d)
  obtain ⟨Z,g,k⟩ := h.2.2.1 t m
  change BanachModule A at Z
  change BanachModuleHom (M A) Z at g
  let l : (ℕ →ᵇ A) →L[A] Z.carrier := g.down
  suffices Set.range (diag A) = {x | l x = 0} by
    rw [this]
    exact isClosed_eq l.continuous continuous_const
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact DFunLike.congr_fun (congrArg ULift.down k.1) y
  · intro hx
    change l x = 0 at hx
    let a : BanachModuleHom (regular A) (M A) := ⟨(ContinuousLinearMap.id A A).smulRight x⟩
    obtain ⟨b,hb,_⟩ := k.2 (W := regular A) a (by
      apply ULift.ext
      apply ContinuousLinearMap.ext
      intro r
      change A at r
      change l ((r : A) • x) = 0
      rw [map_smul,hx,smul_zero])
    refine ⟨b.down (1 : A),?_⟩
    have e := DFunLike.congr_fun (congrArg ULift.down hb) (1 : A)
    exact e.trans (one_smul A x)

lemma banach : IsAbelianCategory (banachModCat A) ↔ Subsingleton A := by
  constructor
  · intro h
    by_contra! hn
    let x := BoundedContinuousFunction.const ℕ (1 : A)
    let y : ℕ →ᵇ A := weight • x
    have mem : y ∈ Set.range (diag A) := by
      rw [← (closed A h).closure_eq,Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨N,hN⟩ := exists_nat_gt (‖(1 : A)‖ / ε)
      let f (n : ℕ) : ℝ := min ((n : ℝ)+1) (N+1 : ℝ)
      have bound (n : ℕ) : 0 ≤ f n ∧ f n ≤ (N:ℝ)+1 :=
        ⟨by unfold f; positivity,min_le_right _ _⟩
      let g : ℕ →ᵇ ℝ := mkOfDiscrete f (N+1) fun a b => by
        rw [Real.dist_eq,abs_le]
        constructor <;> linarith [bound a,bound b]
      refine ⟨_,⟨g • x,rfl⟩,?_⟩
      rw [dist_eq_norm]
      apply lt_of_le_of_lt (b := w N * ‖(1 : A)‖)
      · apply norm_le_of_nonempty.mpr
        intro n
        change ‖w n • (1 : A) - w n • (w n • (f n • (1 : A)))‖ ≤ _
        rw [smul_smul (w n) (f n),← smul_sub,← one_smul ℝ (1 : A),smul_smul (w n * f n),
          mul_one,← sub_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (wp n)]
        by_cases e : n ≤ N
        · rw [show f n = (n:ℝ)+1 from min_eq_left (by gcongr),show w n * (n+1) = 1 from inv_mul_cancel₀ (by positivity)]
          simp only [sub_self,norm_zero,zero_mul,mul_zero]
          exact mul_nonneg (wp _).le (norm_nonneg _)
        · have u : w n ≤ w N := by unfold w; gcongr; omega
          have v : w n * f n ≤ 1 := by
            rw [w,inv_mul_le_iff₀ (by positivity),mul_one]
            exact min_le_left _ _
          rw [Real.norm_eq_abs,abs_of_nonneg (by linarith)]
          apply mul_le_mul u _ (mul_nonneg (sub_nonneg.mpr v) (norm_nonneg _)) (wp _).le
          rw [one_smul]
          apply mul_le_of_le_one_left (norm_nonneg _)
          linarith [mul_nonneg (wp n).le (bound n).1]
      · rw [w,inv_mul_lt_iff₀ (by positivity)]
        linarith [(div_lt_iff₀ hε).mp hN]
    obtain ⟨z,hz⟩ := mem
    obtain ⟨n,hN⟩ := exists_nat_gt (‖z‖ / ‖(1 : A)‖)
    have e : w n • z n = (1 : A) := smul_right_injective A (wp n).ne'
      (congrArg (fun t : ℕ →ᵇ A => t n) hz)
    have t := congrArg norm e
    rw [norm_smul, Real.norm_eq_abs,abs_of_pos (wp n),w,← div_eq_inv_mul,div_eq_iff (by positivity)] at t
    linarith [norm_coe_le_norm z n,(div_lt_iff₀ (norm_pos_iff.mpr (one_ne_zero : (1 : A) ≠ 0))).mp hN,
      norm_pos_iff.mpr (one_ne_zero : (1 : A) ≠ 0)]
  · intro h
    let C := banachModCat A
    have uniq {U V : C.Obj} (f g : C.Hom U V) : f = g := by
      change BanachModule A at U V
      change BanachModuleHom U V at f g
      apply ULift.ext
      apply ContinuousLinearMap.ext
      intro x
      have z (y : V.carrier) : y = 0 := by
        rw [← one_smul A y,show (1:A) = 0 from h.elim _ _,zero_smul]
      exact (z _).trans (z _).symm
    have k {U V W : C.Obj} (i : C.Hom U V) (p : C.Hom V W) : IsKernel C i p :=
      ⟨uniq _ _,fun t _ => ⟨C.zero _ _,uniq _ _,fun _ _ => uniq _ _⟩⟩
    have q {U V W : C.Obj} (i : C.Hom U V) (p : C.Hom V W) : IsCokernel C p i :=
      ⟨uniq _ _,fun t _ => ⟨C.zero _ _,uniq _ _,fun _ _ => uniq _ _⟩⟩
    exact ⟨fun f => ⟨_,_,k (C.id _) f⟩,fun f => ⟨_,_,q f (C.id _)⟩,
      fun f _ => ⟨_,_,k f (C.id _)⟩,fun f _ => ⟨_,_,q (C.id _) f⟩⟩
end
variable {C : AdditiveCategory.{u}} (E : ExactStructure C)
  {T : RawCategory.{u}} (F : CatFunctor (HomotopyCat C) T)
  (H : ∀ {X Y : BoundedChainComplex C} (s : (HomotopyCat C).Hom X Y),
    IsQuasiIso E s → T.IsIso (F.map s))
  {X Y Z : BoundedChainComplex C}
variable {B D J K : C.Obj}
lemma az (f : C.Hom B D) : C.add f (C.zero _ _) = f := by rw [C.add_comm,C.zero_add]
lemma nz : C.neg (C.zero B D) = C.zero B D := by
  simpa only [az] using C.neg_add_cancel (C.zero B D)
lemma inv {f g : C.Hom B D} (h : C.add f g = C.zero _ _) : f = C.neg g := by
  rw [← az f, ← C.neg_add_cancel g, C.add_comm (C.neg g), ← C.add_assoc,h,C.zero_add]
lemma nc (g : C.Hom D J) (f : C.Hom B D) :
    C.comp (C.neg g) f = C.neg (C.comp g f) := by
  apply inv
  rw [← C.add_comp,C.neg_add_cancel,C.zero_comp]
lemma cn (g : C.Hom D J) (f : C.Hom B D) :
    C.comp g (C.neg f) = C.neg (C.comp g f) := by
  apply inv
  rw [← C.comp_add,C.neg_add_cancel,C.comp_zero]
lemma nn (f : C.Hom B D) : C.neg (C.neg f) = f := by
  symm
  apply inv
  rw [C.add_comm,C.neg_add_cancel]
lemma move {a b c d : C.Hom B D} (h : a = C.add (C.add (C.neg b) c) (C.neg d)) :
    C.add c (C.neg a) = C.add b d := by
  have t : C.add (C.add b d) a = c := by
    rw [h,C.add_assoc,C.add_comm (C.add _ c),← C.add_assoc d,
      C.add_comm d,C.neg_add_cancel,C.zero_add,← C.add_assoc,C.add_comm b,C.neg_add_cancel,C.zero_add]
  rw [← t,C.add_assoc,C.add_comm a,C.neg_add_cancel,az]
lemma eqn {a b : C.Hom B D} (h : C.zero _ _ = C.add (C.neg a) b) : a = b := by
  have t := inv h.symm
  simpa only [nn] using congrArg (@C.neg _ _) t

lemma contract {P : BoundedChainComplex C} (h : IsContractible C P) :
    ∃ k : ∀ n : ℤ, C.Hom (P.obj (n+1)) (P.obj n), ∀ n,
      C.id _ = C.add (C.comp (P.d n) (k n)) (C.comp (k (n+1)) (P.d (n+1))) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun n => by simpa only [ChainMap.idMap,nz,az] using hk n⟩
lemma fl (f : C.Hom B D) :
    C.comp (C.fst D J) (C.comp (C.inl D J) f) = f := by
  rw [C.assoc,C.fst_inl,C.id_comp]
lemma fr (f : C.Hom B J) :
    C.comp (C.fst D J) (C.comp (C.inr D J) f) = C.zero _ _ := by
  rw [C.assoc,C.fst_inr,C.zero_comp]
lemma sl (f : C.Hom B D) :
    C.comp (C.snd D J) (C.comp (C.inl D J) f) = C.zero _ _ := by
  rw [C.assoc,C.snd_inl,C.zero_comp]
lemma sr (f : C.Hom B J) :
    C.comp (C.snd D J) (C.comp (C.inr D J) f) = f := by
  rw [C.assoc,C.snd_inr,C.id_comp]
lemma shift {P : ℤ → Type u} (t : ∀ n : ℤ, P (n+1)) :
    ∃ f : ∀ n, P n, ∀ n, f (n+1) = t n := by
  let e := Equiv.addRight (1 : ℤ)
  refine ⟨fun n => (e.apply_symm_apply n) ▸ t (e.symm n), ?_⟩
  intro n
  apply eq_of_heq
  trans t (e.symm (e n))
  · exact eqRec_heq _ _
  · rw [e.symm_apply_apply]
variable {i : C.Hom B D} {p : C.Hom D J}
lemma mono (h : IsKernel C i p) : IsMono C i := by
  intro W a b e
  exact (h.2 (C.comp i b) (by rw [C.assoc,h.1,C.zero_comp])).unique e rfl
lemma epi (h : IsCokernel C p i) : IsEpi C p := by
  intro W a b e
  exact (h.2 (C.comp b p) (by rw [← C.assoc,h.1,C.comp_zero])).unique e rfl

lemma complement (q : IsCokernel C p i) (r : C.Hom D B) (ri : C.comp r i = C.id _) :
    ∃ s : C.Hom J D, C.comp p s = C.id _ ∧ C.comp r s = C.zero _ _ ∧
      C.add (C.comp i r) (C.comp s p) = C.id _ := by
  obtain ⟨s,e,_⟩ := q.2 (C.add (C.neg (C.comp i r)) (C.id _)) (by
    rw [C.add_comp,nc,← C.assoc,ri,C.comp_id,C.id_comp,C.neg_add_cancel])
  refine ⟨s,epi q _ _ ?_,epi q _ _ ?_,?_⟩
  · rw [← C.assoc,e,C.comp_add,cn,C.assoc,q.1,C.zero_comp,nz,C.zero_add,C.comp_id,C.id_comp]
  · rw [← C.assoc,e,C.comp_add,cn,C.assoc,ri,C.id_comp,C.comp_id,C.neg_add_cancel,C.zero_comp]
  · rw [e,← C.add_assoc,C.add_comm (C.comp i r),C.neg_add_cancel,C.zero_add]

lemma ac (S : ∀ {U V W : C.Obj} (j : C.Hom U V) (q : C.Hom V W),
    E.conflation j q ↔ IsSplitConflation C j q) (P : BoundedChainComplex C)
    (h : IsAcyclic E P) : IsContractible C P := by
  obtain ⟨Z,m,e,d,h⟩ := h
  choose r hr using fun n => ((S _ _).mp (h n)).2.2
  choose s hs using fun n => complement (E.isCokernel_of_conflation (h n)) (r n) (hr n)
  refine ⟨fun n => C.comp (s n) (r (n+1)), fun n => ?_⟩
  simp only [ChainMap.idMap,nz,az,← d]
  rw [← C.assoc (m _),C.assoc (e _),(hs n).1,C.id_comp,
    ← C.assoc (s _),C.assoc (r _),hr,C.id_comp,(hs (n+1)).2.2]

lemma dualComp (k : IsKernel C i p) (s : C.Hom J D) (ps : C.comp p s = C.id _) :
    IsSplitConflation C i p := by
  obtain ⟨r,e,_⟩ := k.2 (C.add (C.neg (C.comp s p)) (C.id _)) (by
    rw [C.comp_add,cn,C.assoc,ps,C.id_comp,C.comp_id,C.neg_add_cancel])
  refine ⟨k,⟨k.1,?_⟩,r,mono k _ _ ?_⟩
  · intro W t ht
    refine ⟨C.comp t s,?_,fun u hu => ?_⟩
    · have a := congrArg (fun z => C.comp t z) e
      simp only [C.assoc,ht,C.zero_comp,C.comp_add,cn,C.comp_id] at a
      exact eqn a
    · change C.comp u p = t at hu
      rw [← hu,← C.assoc,ps,C.comp_id]
  · rw [C.assoc,e,C.add_comp,nc,← C.assoc,k.1,C.comp_zero,nz,C.zero_add,C.id_comp,C.comp_id]

lemma km {g : C.Hom J K} (m : IsMono C g) (e : IsKernel C i (C.comp g p)) :
    IsKernel C i p := by
  refine ⟨m _ _ ?_,fun t h => e.2 t ?_⟩
  · rw [C.assoc,e.1,C.comp_zero]
  · rw [← C.assoc,h,C.comp_zero]

lemma reverseAc (S : ∀ {U V W : C.Obj} (j : C.Hom U V) (q : C.Hom V W),
    E.conflation j q ↔ IsSplitConflation C j q) (P : BoundedChainComplex C)
    (w : IsWeaklyIdempotentComplete C) (h : IsContractible C P) : IsAcyclic E P := by
  obtain ⟨k,hk⟩ := contract h
  have step (n : ℤ) {V : C.Obj} {m : C.Hom V (P.obj (n+1))}
      (a : IsKernel C m (P.d (n+1))) :
      ∃ e : C.Hom (P.obj n) V, C.comp m e = P.d n ∧ C.comp e (C.comp (k n) m) = C.id _ := by
    obtain ⟨e,he,_⟩ := a.2 _ (P.d_comp_d n)
    refine ⟨e,he,mono a _ _ ?_⟩
    rw [C.assoc,he,C.comp_id]
    have t := congrArg (fun z => C.comp z m) (hk n)
    simpa only [C.add_comp,← C.assoc,a.1,C.comp_zero,az,C.id_comp] using t.symm
  let rec allK (n : ℤ) : ∃ V, ∃ m : C.Hom V (P.obj n), IsKernel C m (P.d n) := by
    by_cases hn : P.hi < n
    · refine ⟨_,C.id _,?_,fun t _ => ⟨t,C.id_comp _,fun u hu => (C.id_comp u).symm.trans hu⟩⟩
      rw [show C.id (P.obj n) = _ from P.bounded n (.inr hn),C.comp_zero]
    · obtain ⟨V,m,a⟩ := allK (n+1)
      obtain ⟨e,he,es⟩ := step n a
      obtain ⟨U,i,b⟩ := w.2 _ _ es
      refine ⟨U,i,?_,fun t ht => b.2 t (mono a _ _ ?_)⟩
      · rw [← he,← C.assoc,b.1,C.comp_zero]
      · rw [C.assoc,he,ht,C.comp_zero]
  termination_by (P.hi+1-n).toNat
  decreasing_by omega
  choose Z m hm using allK
  choose e he using fun n => step n (hm (n+1))
  refine ⟨Z,m,e,fun n => (he n).1,fun n => (S _ _).mpr (dualComp ?_ _ (he n).2)⟩
  apply km (mono (hm (n+1)))
  rw [(he n).1]
  exact hm n

lemma cone (f : ChainMap X Y) (h : IsContractible C (mappingCone f)) :
    (HomotopyCat C).IsIso (Quot.mk _ f) := by
  obtain ⟨k,hk⟩ := contract h
  simp only [mappingCone] at k hk
  let L (n : ℤ) := C.inl (X.obj (n+1)) (Y.obj n)
  let R (n : ℤ) := C.inr (X.obj (n+1)) (Y.obj n)
  let U (n : ℤ) := C.fst (X.obj (n+1)) (Y.obj n)
  let V (n : ℤ) := C.snd (X.obj (n+1)) (Y.obj n)
  obtain ⟨g,hg⟩ := shift (P := fun n => C.Hom (Y.obj n) (X.obj n))
    (fun n => C.comp (U n) (C.comp (k n) (R (n+1))))
  obtain ⟨a,ha⟩ := shift (P := fun n => C.Hom (X.obj (n+1)) (X.obj n))
    (fun n => C.comp (U n) (C.comp (k n) (L (n+1))))
  have comm (n : ℤ) : C.comp (X.d n) (g n) = C.comp (g (n+1)) (Y.d n) := by
    obtain ⟨n,rfl⟩ := (Equiv.addRight (1 : ℤ)).surjective n
    change C.comp (X.d (n+1)) (g (n+1)) = C.comp (g (n+1+1)) (Y.d (n+1))
    rw [hg,hg]
    have t := congrArg (fun z => C.comp (U (n+1)) (C.comp z (R (n+1)))) (hk n)
    simp only [U,R,C.comp_add,C.add_comp,← C.assoc,fl,fr,C.fst_inr,C.snd_inr,
      C.comp_zero,C.comp_id,C.id_comp,az,C.zero_add,nc,cn,nz] at t
    simpa only [U,R,← C.assoc] using eqn t
  let G : ChainMap Y X := ⟨g,comm⟩
  refine ⟨Quot.mk _ G,Quot.sound (show ChainHomotopy (ChainMap.compMap G f) (ChainMap.idMap X) from ?_),
    Quot.sound (show ChainHomotopy (ChainMap.compMap f G) (ChainMap.idMap Y) from ?_)⟩
  · refine ⟨a,fun m => ?_⟩
    obtain ⟨n,rfl⟩ := (Equiv.addRight (1 : ℤ)).surjective m
    have t := congrArg (fun z => C.comp (U (n+1)) (C.comp z (L (n+1)))) (hk n)
    simp only [U,L,C.comp_add,C.add_comp,← C.assoc,fl,fr,C.fst_inl,C.snd_inl,
      C.comp_zero,C.comp_id,C.id_comp,az,C.zero_add,nc,cn] at t
    change C.add (C.comp (g (n+1+1)) (f.f (n+1+1))) (C.neg (C.id _)) =
      C.add (C.comp (X.d (n+1)) (a (n+1))) (C.comp (a (n+1+1)) (X.d (n+1+1)))
    simp only [hg,ha,U,L,R,← C.assoc]
    apply move
    rw [C.add_assoc,C.add_comm _ (C.neg _)]
    exact t
  · refine ⟨fun n => C.neg (C.comp (V n) (C.comp (k n) (R (n+1)))),fun n => ?_⟩
    have t := congrArg (fun z => C.comp (V (n+1)) (C.comp z (R (n+1)))) (hk n)
    simp only [V,R,C.comp_add,C.add_comp,← C.assoc,sr,sl,C.fst_inr,C.snd_inr,
      C.comp_zero,C.comp_id,C.id_comp,C.zero_add,nc,cn,nz] at t
    simp only [ChainMap.compMap,G,ChainMap.idMap,hg,U,V,R,← C.assoc,nc,cn]
    apply move
    rw [nn,nn,C.add_comm _ (C.comp (f.f _) _)]
    exact t
lemma invert (s : (HomotopyCat C).Hom X Y) (hs : IsQuasiIso E s) :
    (DerivedCat C E).IsIso ((locFunctor C E).map s) :=
  ⟨Quot.mk _ (.bwd s hs (.nil _)), Quot.sound (.bwd_fwd s hs (.nil _)),
    Quot.sound (.fwd_bwd s hs (.nil _))⟩

def ev {Y : BoundedChainComplex C} : DerivedZigzag E X Y → T.Hom (F.obj X) (F.obj Y)
  | .nil _ => T.id _
  | .fwd f p => T.comp (F.map f) (ev p)
  | .bwd s hs p => T.comp (H s hs).choose (ev p)

include H in
lemma sound {p q : DerivedZigzag E X Y} (r : DerivedRel E p q) :
    ev E F H p = ev E F H q := by
  induction r with
  | fwd_id => erw [ev, F.map_id, T.id_comp]
  | fwd_comp => erw [ev, ev, ev, F.map_comp, T.assoc]
  | bwd_fwd s hs => erw [ev, ev, T.assoc, (H s hs).choose_spec.1, T.id_comp]
  | fwd_bwd s hs => erw [ev, ev, T.assoc, (H s hs).choose_spec.2, T.id_comp]
  | cong_fwd _ _ ih => erw [ev, ev, ih]
  | cong_bwd _ _ _ ih => erw [ev, ev, ih]

def em : (DerivedCat C E).Hom X Y → T.Hom (F.obj X) (F.obj Y) :=
  Quot.lift (ev E F H) (fun _ _ => sound E F H)

lemma act (p : DerivedZigzag E Y Z) (q : (DerivedCat C E).Hom X Y) :
    em E F H (derivedAppendLeft p q) = T.comp (ev E F H p) (em E F H q) := by
  induction p with
  | nil => erw [ev, T.id_comp]; rfl
  | fwd f p ih =>
    erw [ev, ← T.assoc, ← ih, derivedAppendLeft]
    generalize derivedAppendLeft p q = z
    exact Quot.inductionOn z fun _ => rfl
  | bwd s hs p ih =>
    erw [ev, ← T.assoc, ← ih, derivedAppendLeft]
    generalize derivedAppendLeft p q = z
    exact Quot.inductionOn z fun _ => rfl

def liftF : CatFunctor (DerivedCat C E) T where
  obj := F.obj
  map := em E F H
  map_id := fun _ => rfl
  map_comp := fun g f => Quot.inductionOn g fun p => act E F H p f

lemma uniqueF (G : CatFunctor (DerivedCat C E) T)
    (e : CatFunctor.compCat G (locFunctor C E) = F) :
    G = liftF E F H := by
  subst F
  have a {P Q : BoundedChainComplex C} (p : DerivedZigzag E P Q) :
      G.map (Quot.mk _ p) = ev E _ H p := by
    induction p with
    | nil => exact G.map_id _
    | fwd f p ih =>
      erw [ev, ← ih]
      exact G.map_comp ((locFunctor C E).map f) (Quot.mk _ p)
    | bwd s hs p ih =>
      erw [ev, ← ih]
      have h := (H s hs).choose_spec.1
      change T.comp _ (G.map ((locFunctor C E).map s)) = _ at h
      generalize (H s hs).choose = v at h ⊢
      erw [← T.id_comp (G.map (Quot.mk _ (.bwd s hs p))), ← h, ← T.assoc,
        ← G.map_comp]
      exact congrArg (fun z => T.comp v (G.map z))
        (Quot.sound (.fwd_bwd s hs p))
  cases G with
  | mk o m hi hc =>
    have b : @m = @(liftF E _ H).map := by
      funext P Q q
      exact Quot.inductionOn q fun p => a p
    unfold liftF
    congr 1

include H in
lemma universal :
    ∃! G : CatFunctor (DerivedCat C E) T,
      CatFunctor.compCat G (locFunctor C E) = F := by
  refine ⟨liftF E F H, ?_, fun G e => uniqueF E F H G e⟩
  cases F
  unfold CatFunctor.compCat liftF
  congr 1
  funext P Q f
  exact T.comp_id _

lemma equival (I : ∀ {P Q : BoundedChainComplex C} (s : (HomotopyCat C).Hom P Q),
    IsQuasiIso E s → (HomotopyCat C).IsIso s) :
    ∃ R : CatFunctor (DerivedCat C E) (HomotopyCat C),
      CatFunctor.compCat R (locFunctor C E) = CatFunctor.idCat (HomotopyCat C) ∧
      CatFunctor.compCat (locFunctor C E) R = CatFunctor.idCat (DerivedCat C E) := by
  obtain ⟨R,h,_⟩ := universal E (CatFunctor.idCat _) I
  refine ⟨R,h, (universal E (locFunctor C E) (invert E)).unique ?_ rfl⟩
  change CatFunctor.compCat (locFunctor C E) (CatFunctor.compCat R (locFunctor C E)) = _
  rw [h]
  rfl

def zeroMap (P Q : BoundedChainComplex C) : ChainMap P Q :=
  ⟨fun _ => C.zero _ _,fun _ => by rw [C.comp_zero,C.zero_comp]⟩

lemma vanish (P : BoundedChainComplex C) (h : IsAcyclic E P) :
    (DerivedCat C E).Isomorphic P (zeroComplex C) := by
  let f := zeroMap (zeroComplex C) P
  have a : IsAcyclic E (mappingCone f) := by
    obtain ⟨Z,m,e,d,h⟩ := h
    let j (n : ℤ) := C.inr C.zeroObj (P.obj n)
    let q (n : ℤ) := C.snd C.zeroObj (P.obj n)
    have l (n : ℤ) : C.comp (j n) (q n) = C.id _ := by
      have t := C.inl_fst_add_inr_snd C.zeroObj (P.obj n)
      rw [← C.comp_id (C.inl _ _),C.zeroObj_id,C.comp_zero,C.zero_comp,C.zero_add] at t
      exact t
    refine ⟨Z,fun n => C.comp (j n) (m n),fun n => C.comp (e n) (q n),?_,?_⟩
    · intro n
      simp only [mappingCone,zeroComplex,f,zeroMap,nz,C.zero_comp,C.comp_zero,C.zero_add,j,q]
      rw [← C.assoc,C.assoc (m _),d]
    · intro n
      refine E.closed_under_iso (C.id _) (j n) (C.id _) ⟨_,C.id_comp _,C.id_comp _⟩
        ⟨q n,C.snd_inr _ _,l n⟩ ⟨_,C.id_comp _,C.id_comp _⟩ ?_ ?_ (h n)
      · rw [C.comp_id]
      · change C.comp (C.id _) (e n) = C.comp (C.comp (e n) (q n)) (j n)
        unfold j q
        rw [C.id_comp,← C.assoc,C.snd_inr,C.comp_id]
  obtain ⟨g,b,c⟩ := invert E (Quot.mk _ f) ⟨f,rfl,a⟩
  exact ⟨g,_,c,b⟩

lemma three (h : E.conflation i p) :
    IsAcyclic E (conflationComplex i p (E.isKernel_of_conflation h).1) := by
  let P := conflationComplex i p (E.isKernel_of_conflation h).1
  let Z (n : ℤ) := if n = 1 then B else if n = 2 then J else C.zeroObj
  let m (n : ℤ) : C.Hom (Z n) (P.obj n) :=
    if e : n = 1 then by subst n; exact i
    else if e : n = 2 then by subst n; exact C.id J
    else C.zero _ _
  let q (n : ℤ) : C.Hom (P.obj n) (Z (n+1)) :=
    if e : n = 0 then by subst n; exact C.id B
    else if e : n = 1 then by subst n; exact p
    else C.zero _ _
  refine ⟨Z,m,q,?_,?_⟩
  · intro n
    by_cases h0 : n = 0
    · subst n; exact C.comp_id i
    by_cases h1 : n = 1
    · subst n; exact C.id_comp p
    have q0 : q n = C.zero _ _ := by unfold q; rw [dif_neg h0,dif_neg h1]
    rw [q0,C.comp_zero]
    change C.zero _ _ = P.d n
    simp only [P,conflationComplex,dif_neg h0,dif_neg h1]
  intro n
  by_cases h0 : n = 0
  · subst n; exact E.id_deflation B
  by_cases h1 : n = 1
  · subst n; exact h
  by_cases h2 : n = 2
  · subst n; exact E.id_inflation J
  have a : n+1 ≠ 1 := by omega
  have b : n+1 ≠ 2 := by omega
  have q0 : q n = C.zero _ _ := by unfold q; rw [dif_neg h0,dif_neg h1]
  have m0 : m n = C.zero _ _ := by unfold m; rw [dif_neg h1,dif_neg h2]
  rw [q0,m0]
  have z {U V W : C.Obj} (u : U = C.zeroObj) (v : V = C.zeroObj) (w : W = C.zeroObj) :
      E.conflation (C.zero U V) (C.zero V W) := by
    subst U V W
    simpa only [C.zeroObj_id] using E.id_deflation C.zeroObj
  apply z
  · unfold Z; rw [if_neg h1,if_neg h2]
  · change (if n = 0 then B else if n = 1 then D else if n = 2 then J else C.zeroObj) = _
    rw [if_neg h0,if_neg h1,if_neg h2]
  · unfold Z; rw [if_neg a,if_neg b]

lemma diff (a b : C.Hom B D) : C.add (C.neg (C.add a (C.neg b))) a = b := by
  symm
  apply eqn
  rw [← C.add_assoc,C.add_comm (C.neg b),C.add_assoc,C.add_comm (C.neg b),C.neg_add_cancel]

lemma nonzero (h : E.conflation i p) (e : ¬ IsSplitConflation C i p) :
    ¬ (HomotopyCat C).Isomorphic (conflationComplex i p (E.isKernel_of_conflation h).1)
      (zeroComplex C) := by
  let P := conflationComplex i p (E.isKernel_of_conflation h).1
  let A (f : ChainMap P P) := ∃ r : C.Hom D B, C.comp r i = f.f 0
  have respect (f g : ChainMap P P) (a : ChainHomotopy f g) : A f = A g := by
    obtain ⟨k,hk⟩ := a
    have t := hk (-1)
    have z : P.d (-1) = C.zero _ _ := by rfl
    rw [z,C.zero_comp,C.zero_add] at t
    change C.add (f.f 0) (C.neg (g.f 0)) = C.comp (k 0) i at t
    apply propext
    constructor
    · rintro ⟨r,hr⟩
      refine ⟨C.add (C.neg (k 0)) r,?_⟩
      erw [C.add_comp,nc,← t,hr]
      exact diff _ _
    · rintro ⟨r,hr⟩
      refine ⟨C.add (k 0) r,?_⟩
      erw [C.add_comp,← t,hr,C.add_assoc,C.neg_add_cancel,az]
  rintro ⟨f,g,a,_⟩
  apply e
  refine ⟨E.isKernel_of_conflation h,E.isCokernel_of_conflation h,?_⟩
  change Quot (@ChainHomotopy C P (zeroComplex C)) at f
  change Quot (@ChainHomotopy C (zeroComplex C) P) at g
  induction f using Quot.inductionOn with
  | _ f =>
    induction g using Quot.inductionOn with
    | _ g =>
      change A (ChainMap.idMap P)
      have t : A (ChainMap.compMap g f) = A (ChainMap.idMap P) :=
        congrArg (Quot.lift A respect) a
      rw [← t]
      refine ⟨C.zero _ _,?_⟩
      change C.comp _ _ = C.comp (g.f 0) (f.f 0)
      erw [C.zero_comp,← C.comp_id (g.f 0),C.zeroObj_id,C.comp_zero,C.zero_comp]

def op (C : AdditiveCategory.{u}) : AdditiveCategory.{u} where
  Obj := C.Obj
  Hom X Y := C.Hom Y X
  id := C.id
  comp g f := C.comp f g
  id_comp := C.comp_id
  comp_id := C.id_comp
  assoc := fun h g f => (C.assoc f g h).symm
  zero X Y := C.zero Y X
  add := C.add
  neg := C.neg
  add_assoc := C.add_assoc
  add_comm := C.add_comm
  zero_add := C.zero_add
  neg_add_cancel := C.neg_add_cancel
  comp_add := fun g a b => C.add_comp a b g
  add_comp := fun a b g => C.comp_add g a b
  comp_zero := C.zero_comp
  zero_comp := C.comp_zero
  zeroObj := C.zeroObj
  zeroObj_id := C.zeroObj_id
  biproduct := C.biproduct
  inl := C.fst
  inr := C.snd
  fst := C.inl
  snd := C.inr
  fst_inl := C.fst_inl
  snd_inr := C.snd_inr
  fst_inr := C.snd_inl
  snd_inl := C.fst_inr
  inl_fst_add_inr_snd := C.inl_fst_add_inr_snd

def Good (C : AdditiveCategory.{u}) (b : Prop) {B D J : C.Obj}
    (i : C.Hom B D) (p : C.Hom D J) :=
  IsKernel C i p ∧ IsCokernel C p i ∧ (b → ∃ r, C.comp r i = C.id _)

variable {b : Prop}
lemma rev (h : Good C b i p) : Good (op C) b p i := by
  refine ⟨h.2.1,h.1,fun t => ?_⟩
  obtain ⟨r,e⟩ := h.2.2 t
  obtain ⟨s,a,_⟩ := complement h.2.1 r e
  exact ⟨s,a⟩

lemma ident (C : AdditiveCategory.{u}) (b : Prop) (X : C.Obj) :
    Good C b (C.id X) (C.zero X C.zeroObj) := by
  refine ⟨⟨C.zero_comp _,fun t _ => ⟨t,C.id_comp _,fun y e => (C.id_comp y).symm.trans e⟩⟩,
    ⟨C.zero_comp _,?_⟩,fun _ => ⟨_,C.id_comp _⟩⟩
  intro W t ht
  rw [C.comp_id] at ht
  refine ⟨C.zero _ _,by dsimp only; rw [C.comp_zero,ht],fun y _ => ?_⟩
  rw [← C.comp_id y,C.zeroObj_id,C.comp_zero]

lemma transport {U V W : C.Obj} {j : C.Hom U V} {q : C.Hom V W}
    {x : C.Hom B U} {y : C.Hom D V} {z : C.Hom J W}
    (hx : C.IsIso x) (hy : C.IsIso y) (hz : C.IsIso z)
    (a : C.comp y i = C.comp j x) (d : C.comp z p = C.comp q y)
    (k : IsKernel C i p) : IsKernel C j q := by
  obtain ⟨u,ux,xu⟩ := hx
  obtain ⟨v,vy,yv⟩ := hy
  obtain ⟨w,wz,zw⟩ := hz
  have ji : C.comp v j = C.comp i u := by
    rw [← C.comp_id j,← xu,C.assoc j,← a,C.assoc,C.assoc,vy,C.id_comp]
  have pq : C.comp p v = C.comp w q := by
    rw [← C.comp_id q,← yv,C.assoc q,← d,C.assoc w,C.assoc w,wz,C.id_comp]
  constructor
  · rw [← C.comp_id j,← xu,C.assoc j,← a,C.assoc q,C.assoc q,← d,← C.assoc z,k.1,C.comp_zero,C.zero_comp]
  intro L t ht
  obtain ⟨r,er,_⟩ := k.2 (C.comp v t) (by rw [C.assoc,pq,← C.assoc,ht,C.comp_zero])
  refine ⟨C.comp x r,by dsimp only; rw [C.assoc,← a,← C.assoc,er,C.assoc,yv,C.id_comp],fun s es => ?_⟩
  change C.comp j s = t at es
  have ee : C.comp u s = r := mono k _ _ (by rw [C.assoc,← ji,← C.assoc,es,er])
  rw [← ee,C.assoc,xu,C.id_comp]

def Push (C : AdditiveCategory.{u}) (b : Prop) :=
  ∀ {B D J K : C.Obj} {i : C.Hom B D} {p : C.Hom D J} (f : C.Hom B K),
    Good C b i p → ∃ V, ∃ j : C.Hom K V, ∃ g : C.Hom D V, ∃ q : C.Hom V J,
      IsPushout C i f g j ∧ Good C b j q

lemma composite (P : Push C b) {U : C.Obj} {j : C.Hom D K} {q : C.Hom K U}
    (h : Good C b i p) (e : Good C b j q) :
    ∃ V, ∃ r : C.Hom K V, Good C b (C.comp j i) r := by
  obtain ⟨V,l,g,s,a,w⟩ := P p e
  have gi : C.comp g (C.comp j i) = C.zero _ _ := by
    rw [C.assoc,a.1,← C.assoc,h.1.1,C.comp_zero]
  have m : IsMono C (C.comp j i) := by
    intro W u v t
    rw [← C.assoc,← C.assoc] at t
    exact mono h.1 _ _ (mono e.1 _ _ t)
  refine ⟨V,g,⟨gi,?_⟩,⟨gi,?_⟩,fun t => ?_⟩
  · intro W t ht
    obtain ⟨d,hd,_⟩ := a.2 q (C.zero _ _) (by rw [e.1.1,C.zero_comp])
    obtain ⟨r,hr,_⟩ := e.1.2 t (by rw [← hd.1,← C.assoc,ht,C.comp_zero])
    obtain ⟨u,hu,_⟩ := h.1.2 r (mono w.1 _ _ (by rw [C.assoc,← a.1,← C.assoc,hr,ht,C.comp_zero]))
    exact ⟨u,by dsimp only; rw [← C.assoc,hu,hr],fun y hy => m _ _ (Eq.trans hy (by rw [← C.assoc,hu,hr]))⟩
  · intro W t ht
    obtain ⟨d,hd,_⟩ := h.2.1.2 (C.comp t j) (by rw [← C.assoc,ht])
    obtain ⟨u,hu,un⟩ := a.2 t d hd.symm
    refine ⟨u,hu.1,fun y hy => un y ⟨hy,epi h.2.1 _ _ ?_⟩⟩
    change C.comp y g = t at hy
    rw [← C.assoc,← a.1,C.assoc,hy,hd]
  · obtain ⟨r,hr⟩ := h.2.2 t
    obtain ⟨u,hu⟩ := e.2.2 t
    exact ⟨C.comp r u,by rw [C.assoc,← C.assoc r,hu,C.comp_id,hr]⟩

def make (C : AdditiveCategory.{u}) (b : Prop) (P : Push C b) (R : Push (op C) b) :
    ExactStructure C where
  conflation := Good C b
  isKernel_of_conflation h := h.1
  isCokernel_of_conflation h := h.2.1
  id_inflation := ident C b
  id_deflation X := rev (C := op C) (ident (op C) b X)
  comp_inflation := composite P
  comp_deflation := by
    intro X Y Z W U i p j q h e
    obtain ⟨V,l,a⟩ := composite R (rev e) (rev h)
    exact ⟨V,l,rev (C := op C) a⟩
  pushout_inflation := P
  pullback_deflation := by
    intro X Y Z W i p f h
    obtain ⟨V,j,g,q,a,e⟩ := R f (rev h)
    exact ⟨V,q,g,j,a,rev (C := op C) e⟩
  closed_under_iso := by
    intro B D J U V W i p j q x y z hx hy hz a d h
    refine ⟨transport hx hy hz a d h.1,?_,?_⟩
    all_goals
      obtain ⟨u,ux,xu⟩ := hx
      obtain ⟨v,vy,yv⟩ := hy
      obtain ⟨w,wz,zw⟩ := hz
      have ji : C.comp v j = C.comp i u := by
        rw [← C.comp_id j,← xu,C.assoc j,← a,C.assoc,C.assoc,vy,C.id_comp]
    · have pq : C.comp p v = C.comp w q := by
        rw [← C.comp_id q,← yv,C.assoc q,← d,C.assoc w,C.assoc w,wz,C.id_comp]
      exact transport (C := op C) (i := p) (p := i) (j := q) (q := j)
        (x := w) (y := v) (z := u) ⟨z,wz,zw⟩ ⟨y,vy,yv⟩ ⟨x,ux,xu⟩ pq ji.symm h.2.1
    · intro t
      obtain ⟨r,er⟩ := h.2.2 t
      exact ⟨C.comp x (C.comp r v),by rw [← C.assoc,← C.assoc,ji,C.assoc r,er,C.id_comp,xu]⟩

lemma extSum {t u : C.Hom (C.biproduct B D) J}
    (a : C.comp t (C.inl B D) = C.comp u (C.inl B D))
    (d : C.comp t (C.inr B D) = C.comp u (C.inr B D)) : t = u := by
  rw [← C.comp_id t,← C.comp_id u,← C.inl_fst_add_inr_snd,C.comp_add,C.comp_add,
    C.assoc,C.assoc t,a,d,C.assoc u,C.assoc u]

lemma pushSplit (C : AdditiveCategory.{u}) : Push C True := by
  intro B D J K i p f h
  obtain ⟨r,ri⟩ := h.2.2 trivial
  obtain ⟨s,ps,rs,e⟩ := complement h.2.1 r ri
  let g := C.add (C.comp (C.inl K J) (C.comp f r)) (C.comp (C.inr K J) p)
  refine ⟨_,C.inl K J,g,C.snd K J,⟨?_,?_⟩,?_⟩
  · simp only [g,C.add_comp,← C.assoc,ri,h.1.1,C.comp_zero,C.comp_id,az]
  · intro W t u a
    let l := C.add (C.comp u (C.fst K J)) (C.comp (C.comp t s) (C.snd K J))
    have l1 : C.comp l (C.inl K J) = u := by
      simp only [l,C.add_comp,← C.assoc,C.fst_inl,C.snd_inl,C.comp_id,C.comp_zero,az]
    have l2 : C.comp l (C.inr K J) = C.comp t s := by
      simp only [l,C.add_comp,← C.assoc,C.fst_inr,C.snd_inr,C.comp_id,C.comp_zero,C.zero_add]
    refine ⟨l,⟨?_,l1⟩,fun y hy => extSum (hy.2.trans l1.symm) ?_⟩
    · unfold g
      rw [C.comp_add,C.assoc,l1,C.assoc l,l2,C.assoc u,← a,← C.assoc,← C.assoc,← C.comp_add,e,C.comp_id]
    · have gs : C.comp g s = C.inr K J := by
        simp only [g,C.add_comp,← C.assoc,rs,ps,C.comp_zero,C.comp_id,C.zero_add]
      rw [l2,← gs,C.assoc,hy.1]
  · have a : IsKernel C (C.inl K J) (C.snd K J) := by
      refine ⟨C.snd_inl _ _,?_⟩
      intro W t ht
      refine ⟨C.comp (C.fst _ _) t,?_,fun u hu => ?_⟩
      · have d := congrArg (fun z => C.comp z t) (C.inl_fst_add_inr_snd K J)
        simpa only [C.add_comp,← C.assoc,ht,C.comp_zero,az,C.id_comp] using d
      · change C.comp (C.inl K J) u = t at hu
        rw [← hu,fl]
    exact ⟨a,(dualComp a _ (C.snd_inr _ _)).2.1,fun _ => ⟨_,C.fst_inl _ _⟩⟩

lemma minimum (h : IsSplitConflation C i p) : E.conflation i p := by
  obtain ⟨r,ri⟩ := h.2.2
  obtain ⟨s,ps,rs,e⟩ := complement h.2.1 r ri
  obtain ⟨V,j,g,q,a,d⟩ := E.pushout_inflation (C.zero _ B) (E.id_deflation J)
  obtain ⟨y,⟨yg,yj⟩,_⟩ := a.2 s i (by rw [C.comp_zero,C.comp_zero])
  let v := C.add (C.comp j r) (C.comp g p)
  have vy : C.comp v y = C.id _ := by
    apply (a.2 g j a.1).unique
    · simp only [← C.assoc,yg,yj,v,C.add_comp,rs,ps,ri,h.1.1,C.comp_zero,C.comp_id,C.zero_add,az,and_self]
    · exact ⟨C.id_comp _,C.id_comp _⟩
  have yv : C.comp y v = C.id _ := by
    unfold v
    rw [C.comp_add,C.assoc,C.assoc y,yj,yg,e]
  have cq := E.isCokernel_of_conflation d
  obtain ⟨z,zq,_⟩ := cq.2 (C.comp p y) (by rw [← C.assoc,yj,h.1.1])
  obtain ⟨w,wp,_⟩ := h.2.1.2 (C.comp q v) (by
    have vi : C.comp v i = j := by
      simp only [v,C.add_comp,← C.assoc,ri,h.1.1,C.comp_zero,C.comp_id,az]
    rw [← C.assoc,vi,cq.1])
  refine E.closed_under_iso (C.id B) y z ⟨_,C.id_comp _,C.id_comp _⟩ ⟨v,vy,yv⟩
    ⟨w,epi cq _ _ ?_,epi h.2.1 _ _ ?_⟩ (by rw [C.comp_id,yj]) zq d
  · rw [← C.assoc,zq,C.assoc,wp,← C.assoc,vy,C.comp_id,C.id_comp]
  · rw [← C.assoc,wp,C.assoc,zq,← C.assoc,yv,C.comp_id,C.id_comp]

lemma maximal (C : AdditiveCategory.{u})
    (co : ∀ {U V : C.Obj} (f : C.Hom U V), ∃ W, ∃ q : C.Hom V W, IsCokernel C q f)
    (stable : ∀ {U V W L : C.Obj} {j : C.Hom U V} {f : C.Hom U W}
      {g : C.Hom V L} {k : C.Hom W L}, (∃ Z, ∃ p : C.Hom V Z, IsKernel C j p) →
      IsPushout C j f g k → ∃ Z, ∃ p : C.Hom L Z, IsKernel C k p) : Push C False := by
  intro B D J K i p f h
  let l := C.add (C.comp (C.inl D K) i) (C.comp (C.inr D K) (C.neg f))
  obtain ⟨V,q,cq⟩ := co l
  let g := C.comp q (C.inl D K)
  let j := C.comp q (C.inr D K)
  have a : IsPushout C i f g j := by
    constructor
    · symm
      apply eqn
      have t := cq.1
      unfold l at t
      rw [C.comp_add,C.assoc,C.assoc q,cn,C.add_comm] at t
      exact t.symm
    intro W t u e
    let d := C.add (C.comp t (C.fst D K)) (C.comp u (C.snd D K))
    have dl : C.comp d (C.inl D K) = t := by
      simp only [d,C.add_comp,← C.assoc,C.fst_inl,C.snd_inl,C.comp_id,C.comp_zero,az]
    have dr : C.comp d (C.inr D K) = u := by
      simp only [d,C.add_comp,← C.assoc,C.fst_inr,C.snd_inr,C.comp_id,C.comp_zero,C.zero_add]
    obtain ⟨v,hv,_⟩ := cq.2 d (by
      unfold l
      rw [C.comp_add,C.assoc,dl,C.assoc d,dr,cn,e,C.add_comm,C.neg_add_cancel])
    refine ⟨v,⟨by unfold g; rw [C.assoc,hv,dl],by unfold j; rw [C.assoc,hv,dr]⟩,
      fun y hy => epi cq _ _ ?_⟩
    rw [hv]
    apply extSum
    · rw [← C.assoc,dl]; exact hy.1
    · rw [← C.assoc,dr]; exact hy.2
  obtain ⟨r,⟨rg,rj⟩,_⟩ := a.2 p (C.zero _ _) (by rw [h.1.1,C.zero_comp])
  have cr : IsCokernel C r j := by
    refine ⟨rj,?_⟩
    intro W t ht
    obtain ⟨u,hu,_⟩ := h.2.1.2 (C.comp t g) (by rw [← C.assoc,a.1,C.assoc,ht,C.zero_comp])
    refine ⟨u,?_,fun y hy => epi h.2.1 _ _ ?_⟩
    · exact (a.2 (C.comp t g) (C.comp t j) (by rw [← C.assoc,a.1,C.assoc])).unique
        ⟨by rw [← C.assoc,rg,hu],by rw [← C.assoc,rj,C.comp_zero,ht]⟩ ⟨rfl,rfl⟩
    · change C.comp y r = t at hy
      rw [← rg,C.assoc,hy,rg,hu]
  obtain ⟨Z,w,kw⟩ := stable ⟨_,_,h.1⟩ a
  obtain ⟨z,hz,_⟩ := cr.2 w kw.1
  refine ⟨V,j,g,r,a,⟨rj,fun t ht => kw.2 t ?_⟩,cr,False.elim⟩
  rw [← hz,← C.assoc,ht,C.comp_zero]

end
end Help

open Help

theorem OMA.solution : type_of% @OMA.S_mo_196215.main := by
  refine ⟨fun A _ _ _ => banach A,?_,?_,?_,?_⟩
  · intro C
    refine ⟨make C True (pushSplit C) (pushSplit (op C)),?_,?_⟩
    · intro X Y Z i p
      exact ⟨fun h => ⟨h.1,h.2.1,h.2.2 trivial⟩,fun h => ⟨h.1,h.2.1,fun _ => h.2.2⟩⟩
    · intro E X Y Z i p h
      exact Help.minimum E ⟨h.1,h.2.1,h.2.2 trivial⟩
  · intro Q
    let C := Q.toAdditiveCategory
    refine ⟨make C False (maximal C Q.hasCokernel Q.pushout_kernel)
      (maximal (op C) Q.hasKernel Q.pullback_cokernel),?_,?_⟩
    · intro X Y Z i p
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,False.elim⟩⟩
    · intro E X Y Z i p h
      exact ⟨E.isKernel_of_conflation h,E.isCokernel_of_conflation h,False.elim⟩
  · intro C E
    refine ⟨invert E,fun T F H => universal E F H,?_⟩
    intro X Y Z i p h e
    exact ⟨vanish E _ (three E h),nonzero E h e⟩
  · intro C E S
    have I {X Y : BoundedChainComplex C} (s : (HomotopyCat C).Hom X Y)
        (h : IsQuasiIso E s) : (HomotopyCat C).IsIso s := by
      obtain ⟨f,rfl,a⟩ := h
      exact cone f (ac E S _ a)
    exact ⟨ac E S,I,equival E I,fun w P => ⟨ac E S P,reverseAc E S P w⟩⟩
