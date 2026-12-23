import OMAStatements.S_mo_244709
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_244709
namespace WittProof
variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

lemma ae {s : CRingHom A B} {t : CRingHom A C} {f g : OMA.S_mo_244709.AlgHom s t}
    (h : ∀ x, f.hom.toFun x = g.hom.toFun x) : f = g := by
  cases f with | mk f _ =>
    cases g with | mk g _ =>
      cases f
      cases g
      obtain rfl := funext h
      rfl

lemma we {s : CRingHom A B} {t : Witt2Hom A C} {f g : Witt2AlgHom s t}
    (h : ∀ x, f.hom.toFun x = g.hom.toFun x) : f = g := by
  cases f with | mk f _ =>
    cases g with | mk g _ =>
      cases f
      cases g
      obtain rfl := funext h
      rfl

lemma mz (f : CRingHom A B) : f.toFun 0 = 0 := by
  apply add_left_cancel (a := f.toFun 0)
  rw [← f.map_add, add_zero, add_zero]

lemma ms (f : CRingHom A B) (x y : A) :
    f.toFun (x-y) = f.toFun x - f.toFun y := by
  apply eq_sub_iff_add_eq.mpr
  rw [← f.map_add, sub_add_cancel]

lemma mt (f : CRingHom A B) : f.toFun 2 = 2 := by
  rw [← one_add_one_eq_two, f.map_add, f.map_one, one_add_one_eq_two]

omit [CommRing A] in
lemma wc (x y : Witt2 A) (h : x.c0 = y.c0) (k : x.c1 = y.c1) : x = y :=
  congrArg₂ Witt2.mk h k

lemma laws (A : Type) [CommRing A] : IsWitt2CommRing A := by
  unfold IsWitt2CommRing
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intros; apply wc <;> simp only [witt2Add, witt2Mul, witt2Zero, witt2One, witt2Neg] <;> ring

lemma ga (x y : Witt2 A) :
    witt2Ghost1 (witt2Add x y) = witt2Ghost1 x + witt2Ghost1 y := by
  simp only [witt2Ghost1, witt2Add]
  ring

lemma gm (x y : Witt2 A) :
    witt2Ghost1 (witt2Mul x y) = witt2Ghost1 x * witt2Ghost1 y := by
  simp only [witt2Ghost1, witt2Mul]
  ring

def mix (e x y : C) := e*x + (1-e)*y

lemma same (e x : C) : mix e x x = x := by unfold mix; ring

lemma ma (e x y z w : C) :
    mix e (x+y) (z+w) = mix e x z + mix e y w := by unfold mix; ring

lemma mm {e : C} (h : e*e = e) (x y z w : C) :
    mix e (x*y) (z*w) = mix e x z * mix e y w := by
  unfold mix
  linear_combination (z-x)*(y-w)*h

lemma liftId (q : CRingHom C D) (sur : ∀ y, ∃ c, q.toFun c = y)
    (sq : ∀ c d, q.toFun c = 0 → q.toFun d = 0 → c*d = 0)
    (b : D) (hb : b*b = b) :
    ∃ e : C, e*e = e ∧ q.toFun e = b ∧
      ∀ f, f*f = f → q.toFun f = b → f = e := by
  obtain ⟨x,hx⟩ := sur b
  let e := x*x + (x*x-x)*(-2*x)
  have he : e*e = e := by
    have hz : q.toFun (x*x-x) = 0 := by rw [ms,q.map_mul,hx,hb,sub_self]
    unfold e
    linear_combination (4*x^2-4*x-3) * sq _ _ hz hz
  have qe : q.toFun e = b := by
    unfold e
    rw [q.map_add,q.map_mul,q.map_mul,ms,q.map_mul,hx,hb,sub_self,zero_mul,add_zero]
  refine ⟨e,he,qe,?_⟩
  intro f hf qf
  have hz : q.toFun (f-e) = 0 := by rw [ms,qf,qe,sub_self]
  have h := sq _ _ hz hz
  linear_combination (f-e)*h - (f+1-3*e)*hf + (e+1-3*f)*he

def p (A : Type) [CommRing A] : Prod2 A := ⟨1,0⟩
def E (A : Type) [CommRing A] : Witt2 (Prod2 A) := ⟨p A,0⟩
def L (x : Witt2 (Prod2 A)) : Witt2 A := ⟨x.c0.fst,x.c1.fst⟩
def R (x : Witt2 (Prod2 A)) : Witt2 A := ⟨x.c0.snd,x.c1.snd⟩

omit [CommRing A] in
lemma pc (x y : Prod2 A) (h : x.fst = y.fst) (k : x.snd = y.snd) : x = y :=
  congrArg₂ Prod2.mk h k

lemma pp : p A * p A = p A := by
  apply pc
  · exact one_mul _
  · exact zero_mul _

lemma ee : witt2Mul (E A) (E A) = E A := by
  apply wc
  · exact pp
  · simp [witt2Mul,E]

lemma proj (x : Witt2 A) :
    witt2Mul (E A) (witt2Map (prod2Diag A) x) =
      ⟨⟨x.c0,0⟩,⟨x.c1,0⟩⟩ := by
  simp only [witt2Mul,E,pp,mul_zero,zero_mul,add_zero]
  apply wc <;> apply pc
  · exact one_mul _
  · exact zero_mul _
  · exact one_mul _
  · exact zero_mul _

lemma formula {α : Witt2Hom A C} (φ : Witt2AlgHom (prod2Diag A) α)
    (x : Witt2 (Prod2 A)) :
    φ.hom.toFun x = mix (φ.hom.toFun (E A)) (α.toFun (L x)) (α.toFun (R x)) := by
  have h : witt2Add x (witt2Mul (E A) (witt2Map (prod2Diag A) (R x))) =
      witt2Add (witt2Mul (E A) (witt2Map (prod2Diag A) (L x)))
        (witt2Map (prod2Diag A) (R x)) := by
    rw [proj,proj]
    simp only [witt2Add,sub_eq_add_neg]
    apply wc <;> apply pc
    · rfl
    · exact (add_zero _).trans (zero_add _).symm
    · rfl
    · change x.c1.snd + 0 + -(x.c0.snd * 0) = 0 + x.c1.snd + -(0 * x.c0.snd)
      simp
  have t := congrArg φ.hom.toFun h
  simp only [φ.hom.map_add,φ.hom.map_mul,φ.commutes] at t
  unfold mix
  linear_combination t

lemma splitEt (A : Type) [CommRing A] : IsWitt2FormallyEtale (prod2Diag A) := by
  intro C D _ _ α s red ψ
  have hb : ψ.hom.toFun (p A) * ψ.hom.toFun (p A) = ψ.hom.toFun (p A) := by
    rw [← ψ.hom.map_mul,pp]
  obtain ⟨e,he,qe,un⟩ := liftId red.q red.q_surj red.sq_zero _ hb
  constructor
  · let F : Witt2Hom (Prod2 A) C := {
      toFun := fun x => mix e (α.toFun (L x)) (α.toFun (R x))
      map_one := (same e (α.toFun (witt2One A))).trans α.map_one
      map_add := by
        intro x y
        rw [← ma,← α.map_add,← α.map_add]
        simp only [witt2Add,sub_eq_add_neg,L,R]
        rfl
      map_mul := by
        intro x y
        rw [← mm he,← α.map_mul,← α.map_mul]
        simp only [witt2Mul,← one_add_one_eq_two,L,R]
        rfl }
    refine ⟨⟨F,fun x => same e (α.toFun x)⟩,?_⟩
    intro x
    have h : witt2Trunc x + p A * (prod2Diag A).toFun x.c0.snd =
        p A * (prod2Diag A).toFun x.c0.fst + (prod2Diag A).toFun x.c0.snd := by
      apply pc
      · change x.c0.fst + 1*x.c0.snd = 1*x.c0.fst + x.c0.snd
        simp
      · change x.c0.snd + 0*x.c0.snd = 0*x.c0.fst + x.c0.snd
        simp
    have t := congrArg ψ.hom.toFun h
    simp only [ψ.hom.map_add,ψ.hom.map_mul,ψ.commutes] at t
    simp only [F,mix,red.q.map_add,red.q.map_mul,ms,red.q.map_one,qe,red.q_compat]
    simp only [L,R,witt2Trunc] at *
    linear_combination -t
  · intro f g hf hg
    have key (φ : Witt2AlgHom (prod2Diag A) α)
        (h : red.q.toFun (φ.hom.toFun (E A)) = ψ.hom.toFun (p A)) :
        φ.hom.toFun (E A) = e := by
      apply un _ _ h
      rw [← φ.hom.map_mul,ee]
    apply we
    intro x
    rw [formula f,formula g,key f (hf _),key g (hg _)]

variable {u : A}

lemma inv (hu : 2*u = 1) (x : Witt2 A) :
    witt2GhostInv u (witt2Trunc x) (witt2Ghost1 x) = x := by
  refine wc _ _ rfl ?_
  simp only [witt2GhostInv,witt2Ghost1,witt2Trunc]
  linear_combination x.c1 * hu

lemma gi (hu : 2*u = 1) (x y : A) :
    witt2Ghost1 (witt2GhostInv u x y) = y := by
  simp only [witt2Ghost1,witt2GhostInv]
  linear_combination (y-x*x)*hu

lemma ge (hu : 2*u = 1) {x y : Witt2 A} (h : x.c0 = y.c0)
    (k : witt2Ghost1 x = witt2Ghost1 y) : x = y := by
  exact (inv hu x).symm.trans ((congrArg₂ (witt2GhostInv u) h k).trans (inv hu y))

lemma gd (hu : 2*u = 1) (x : A) : witt2Ghost1 (witt2Diag u x) = x := gi hu x x

lemma g0 (hu : 2*u = 1) : witt2Ghost1 (witt2Idem0 u) = 0 := by
  simp [witt2Ghost1,witt2Idem0,hu]

lemma g1 (hu : 2*u = 1) : witt2Ghost1 (witt2Idem1 u) = 1 := by
  simp [witt2Ghost1,witt2Idem1,hu]

lemma go : witt2Ghost1 (witt2One A) = 1 := by simp [witt2Ghost1,witt2One]

def diag (hu : 2*u = 1) (α : Witt2Hom A C) : CRingHom A C where
  toFun x := α.toFun (witt2Diag u x)
  map_one := by
    rw [show witt2Diag u 1 = witt2One A from ge hu rfl ((gd hu _).trans go.symm),α.map_one]
  map_add x y := by
    rw [← α.map_add]
    apply congrArg α.toFun
    refine ge hu rfl ?_
    rw [ga,gd hu,gd hu,gd hu]
  map_mul x y := by
    rw [← α.map_mul]
    apply congrArg α.toFun
    refine ge hu rfl ?_
    rw [gm,gd hu,gd hu,gd hu]

lemma idem (hu : 2*u = 1) (α : Witt2Hom A C) :
    α.toFun (witt2Idem0 u) * α.toFun (witt2Idem0 u) = α.toFun (witt2Idem0 u) := by
  rw [← α.map_mul]
  apply congrArg α.toFun
  apply ge hu (one_mul (1 : A))
  rw [gm,g0 hu,zero_mul]

lemma complement (hu : 2*u = 1) (α : Witt2Hom A C) :
    1 - α.toFun (witt2Idem0 u) = α.toFun (witt2Idem1 u) := by
  symm
  apply eq_sub_iff_add_eq.mpr
  rw [← α.map_add,← α.map_one]
  apply congrArg α.toFun
  apply ge hu (zero_add (1 : A))
  rw [ga,g0 hu,g1 hu,go,add_zero]

lemma expand (hu : 2*u = 1) (α : Witt2Hom A C) (x : Witt2 A) :
    mix (α.toFun (witt2Idem0 u)) ((diag hu α).toFun (witt2Trunc x))
      ((diag hu α).toFun (witt2Ghost1 x)) = α.toFun x := by
  simp only [mix,complement hu,diag,← α.map_mul,← α.map_add]
  apply congrArg α.toFun
  apply ge hu
  · simp [witt2Mul,witt2Add,witt2Idem0,witt2Idem1,witt2Diag,witt2Trunc]
  · rw [ga,gm,gm,g0 hu,g1 hu,gd hu,gd hu,zero_mul,one_mul,zero_add]

lemma mapped (s : CRingHom A B) (hu : 2*u = 1) : 2*s.toFun u = 1 := by
  rw [← mt s,← s.map_mul,hu,s.map_one]

variable {s : CRingHom A B} {α : Witt2Hom A C}

def forward (hu : 2*u = 1) (φ : Witt2AlgHom s α) :
    OMA.S_mo_244709.AlgHom s (diag hu α) where
  hom := diag (mapped s hu) φ.hom
  commutes a := by
    simp only [diag,← φ.commutes,witt2Diag,witt2Map,s.map_mul,ms]

def backward (hu : 2*u = 1) (ψ : OMA.S_mo_244709.AlgHom s (diag hu α)) :
    Witt2AlgHom s α where
  hom := {
    toFun := fun x => mix (α.toFun (witt2Idem0 u)) (ψ.hom.toFun (witt2Trunc x))
      (ψ.hom.toFun (witt2Ghost1 x))
    map_one := by rw [go,show witt2Trunc (witt2One B) = 1 from rfl,ψ.hom.map_one,same]
    map_add := by
      intro x y
      rw [ga,← ma,← ψ.hom.map_add,← ψ.hom.map_add]
      rfl
    map_mul := by
      intro x y
      rw [gm,← mm (idem hu α),← ψ.hom.map_mul,← ψ.hom.map_mul]
      rfl }
  commutes x := by
    have h : witt2Ghost1 (witt2Map s x) = s.toFun (witt2Ghost1 x) := by
      simp only [witt2Ghost1,witt2Map,s.map_add,s.map_mul,mt]
    simp only [h,show witt2Trunc (witt2Map s x) = s.toFun (witt2Trunc x) from rfl,
      ψ.commutes,expand hu]

lemma bf (hu : 2*u = 1) (φ : Witt2AlgHom s α) :
    backward hu (forward hu φ) = φ := by
  apply we
  intro x
  have h : witt2Map s (witt2Idem0 u) = witt2Idem0 (s.toFun u) := by
    simp only [witt2Map,witt2Idem0,s.map_one]
    rw [← zero_sub u,ms,mz,zero_sub]
  simp only [backward,forward,← φ.commutes,h]
  exact expand (mapped s hu) φ.hom x

lemma fb (hu : 2*u = 1) (ψ : OMA.S_mo_244709.AlgHom s (diag hu α)) :
    forward hu (backward hu ψ) = ψ := by
  apply ae
  intro b
  simp only [forward,diag,backward,gd (mapped s hu)]
  exact same _ (ψ.hom.toFun b)

variable {t : CRingHom A D} (red : SqZeroReduction α t)
    (kill : ∀ (φ : Witt2AlgHom s α) (b : B),
      red.q.toFun (φ.hom.toFun (witt2Versch b)) = 0)

include kill in
lemma factor (φ : Witt2AlgHom s α) (x : Witt2 B) :
    red.q.toFun (φ.hom.toFun x) = red.q.toFun (φ.hom.toFun ⟨x.c0,0⟩) := by
  have h : witt2Add ⟨x.c0,0⟩ (witt2Versch x.c1) = x := by
    simp [witt2Add,witt2Versch]
  calc
    _ = red.q.toFun (φ.hom.toFun (witt2Add ⟨x.c0,0⟩ (witt2Versch x.c1))) := by rw [h]
    _ = _ := by rw [φ.hom.map_add,red.q.map_add,kill,add_zero]

def reduceMap (φ : Witt2AlgHom s α) : OMA.S_mo_244709.AlgHom s t where
  hom := {
    toFun := fun b => red.q.toFun (φ.hom.toFun ⟨b,0⟩)
    map_one := by
      change red.q.toFun (φ.hom.toFun (witt2One B)) = _
      rw [φ.hom.map_one,red.q.map_one]
    map_add := by
      intro x y
      rw [← red.q.map_add,← φ.hom.map_add,factor red kill φ (witt2Add _ _)]
      rfl
    map_mul := by
      intro x y
      rw [← red.q.map_mul,← φ.hom.map_mul,factor red kill φ (witt2Mul _ _)]
      rfl }
  commutes a := by
    have h := red.q_compat (⟨a,0⟩ : Witt2 A)
    rw [← φ.commutes,factor red kill] at h
    exact h

end WittProof
open WittProof

theorem OMA.solution : type_of% @OMA.S_mo_244709.main := by
  refine ⟨?_,?_,?_⟩
  · intro A _
    refine ⟨laws A,?_,fun x y => ⟨rfl,rfl,ga x y,gm x y⟩,?_,?_⟩
    · intro B _ f
      refine ⟨?_,?_,?_⟩ <;> intros <;>
        simp only [witt2Map,witt2One,witt2Add,witt2Mul,f.map_one,f.map_add,f.map_mul,mz,ms,WittProof.mt]
    · intro x
      constructor
      · intro h
        exact ⟨x.c1,wc _ _ h.symm rfl⟩
      · rintro ⟨a,rfl⟩
        rfl
    · intro h a b
      simp [witt2Mul,witt2Versch,witt2Zero,h]
  · intro A _ _
    refine ⟨splitEt A,?_⟩
    intro B C D _ _ _ s α t red et kill
    refine ⟨reduceMap red kill,fun _ _ => rfl,?_,?_⟩
    · intro ψ
      obtain ⟨φ,h⟩ := (et C D α t red ψ).1
      exact ⟨φ,ae (fun b => h ⟨b,0⟩)⟩
    · intro f g h
      apply (et C D α t red (reduceMap red kill f)).2 f g
      · exact factor red kill f
      · rw [h]
        exact factor red kill g
  · intro A _ u hu
    refine ⟨inv hu,fun x y => ⟨rfl,gi hu x y⟩,?_⟩
    intro B C _ _ s α
    refine ⟨diag hu α,forward hu,backward hu,fun _ => rfl,fun _ _ => rfl,?_,bf hu,fb hu⟩
    intro ψ x
    simp only [backward,mix,complement hu]
