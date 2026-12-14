import OMAStatements.S_mo_149226
import Mathlib

open OMA.S_mo_149226 FirstOrder Language
namespace Helpers
noncomputable section
variable {L : FirstOrder.Language.{0,0}} {M : Type} [L.Structure M] [Nontrivial M]

open private k0RingSetoid disjExtEquiv prodExtEquiv realize_eqVars_box
  mem_disjUnion_iff_box mkDisj mkDisj_eta_box mkDisj_zero_box disjLeft
  disjLeft_mkDisj_box tagZero_ne_tagOne_box from OMAStatements.S_mo_149226

def q (A : DefSet L M) : K0Monoid L M := Quotient.mk (K0Setoid L M) A

def pair (x y : K0Monoid L M) : K₀ L M := Quotient.mk (k0RingSetoid L) (x,y)

lemma addC (A B : DefSet L M) :
    classOf (disjUnion A B) = classOf A + classOf B := by
  change pair (q A + q B) 0 = pair (q A + q B) (0 + 0)
  rw [add_zero]

lemma mulC (A B : DefSet L M) :
    classOf (prodSet A B) = classOf A * classOf B := by
  change pair (q A * q B) 0 = pair (q A * q B + 0 * 0) (q A * 0 + 0 * q B)
  simp

lemma same {A B : DefSet L M} (h : Nonempty (DefBijection A B)) :
    classOf A = classOf B :=
  congrArg (fun x => pair x (0 : K0Monoid L M)) (show q A = q B from Quotient.sound h)

lemma rep (x : K₀ L M) : ∃ A B : DefSet L M, x = classOf A - classOf B := by
  refine Quotient.inductionOn x ?_
  rintro ⟨a,b⟩
  refine Quotient.inductionOn₂ a b fun A B => ⟨A,B,?_⟩
  rw [sub_eq_add_neg]
  change pair (q A) (q B) = pair (q A + 0) (0 + q B)
  simp

lemma universal {R : Type} [CommRing R] (χ : WeakEulerChar L M R) :
    ∃! f : K₀ L M →+* R, ∀ A, f (classOf A) = χ.toFun A := by
  let g : K0Monoid L M →+* R :=
    { toFun := Quotient.lift χ.toFun (fun _ _ h => χ.map_bijection h)
      map_zero' := χ.map_empty
      map_one' := χ.map_unit
      map_add' := fun a b => Quotient.inductionOn₂ a b χ.map_disjUnion
      map_mul' := fun a b => Quotient.inductionOn₂ a b χ.map_prodSet }
  let F : K₀ L M → R := Quotient.lift (s := k0RingSetoid L)
    (fun p => g p.1 - g p.2) (by
      rintro x y ⟨e,h⟩
      have t := congrArg g h
      simp only [map_add, add_left_inj] at t
      exact sub_eq_sub_iff_add_eq_add.mpr t)
  let f : K₀ L M →+* R :=
    { toFun := F
      map_zero' := show g 0 - g 0 = 0 by simp
      map_one' := show g 1 - g 0 = 1 by simp
      map_add' := by
        intro a b
        refine Quotient.inductionOn₂ a b fun x y => ?_
        change g (x.1 + y.1) - g (x.2 + y.2) = g x.1 - g x.2 + (g y.1 - g y.2)
        simp only [map_add]
        ring
      map_mul' := by
        intro a b
        refine Quotient.inductionOn₂ a b fun x y => ?_
        change g (x.1 * y.1 + x.2 * y.2) - g (x.1 * y.2 + x.2 * y.1) =
          (g x.1 - g x.2) * (g y.1 - g y.2)
        simp only [map_add, map_mul]
        ring }
  have hf (A : DefSet L M) : f (classOf A) = χ.toFun A := by
    change g (q A) - g 0 = g (q A)
    simp
  refine ⟨f,hf,fun k hk => ?_⟩
  apply RingHom.ext
  intro x
  obtain ⟨A,B,rfl⟩ := rep x
  rw [map_sub, map_sub, hk, hk, hf, hf]

omit [Nontrivial M] in
lemma vars {α : Type} {n : ℕ} (f g : Fin n → α) (v : α → M) :
    (eqVars (L := L) f g).Realize v ↔ ∀ i, v (f i) = v (g i) :=
  (realize_eqVars_box f g v).down

omit [Nontrivial M] in
lemma memErase (A : DefSet L M) (a x : Fin A.arity → M) :
    x ∈ (erasePoint A a).ext ↔ x ∈ A.ext ∧ x ≠ a := by
  simp only [DefSet.ext, Set.mem_ofPred_eq, erasePoint, Formula.realize_inf,
    Formula.realize_not, eqTuple, vars, Sum.elim_inr, Function.comp_apply,
    Sum.elim_inl, id_eq, ne_eq, funext_iff]
  rfl

noncomputable abbrev plus (A : DefSet L M) := disjUnion A (unitSet L M)
def incl (A : DefSet L M) (a : Fin A.arity → M) : Fin (plus A).arity → M :=
  mkDisj tagZero a (fun _ => tagZero)
def pt (A : DefSet L M) : Fin (plus A).arity → M :=
  mkDisj tagOne (fun _ => tagZero) (fun _ => tagZero)

omit [L.Structure M] in
lemma tag (A : DefSet L M) (a : Fin A.arity → M) : incl A a 0 = tagZero :=
  (mkDisj_zero_box _ _ _).down

omit [L.Structure M] in
lemma other (A : DefSet L M) : pt A 0 = tagOne := (mkDisj_zero_box _ _ _).down

omit [L.Structure M] in
lemma proj (A : DefSet L M) (a : Fin A.arity → M) : disjLeft (incl A a) = a :=
  (disjLeft_mkDisj_box _ _ _).down

omit [L.Structure M] in
lemma distinct (A : DefSet L M) (a : Fin A.arity → M) : incl A a ≠ pt A := by
  intro h
  exact tagZero_ne_tagOne_box.down ((tag A a).symm.trans (by rw [h, other] : incl A a 0 = tagOne))

lemma casesPlus (A : DefSet L M) (x : Fin (plus A).arity → M) :
    x ∈ (plus A).ext ↔ (∃ a ∈ A.ext, x = incl A a) ∨ x = pt A := by
  rw [(mem_disjUnion_iff_box A (unitSet L M) x).down]
  constructor
  · rintro (⟨h,u,v⟩ | ⟨h,u,v⟩)
    · exact .inl ⟨_,u,by rw [← (mkDisj_eta_box x).down, h, funext v, incl,
        (disjLeft_mkDisj_box _ _ _).down]⟩
    · right
      rw [← (mkDisj_eta_box x).down, h, funext u, pt]
      exact congrArg (mkDisj tagOne (fun _ => tagZero)) (funext fun i => Fin.elim0 i)
  · rintro (⟨a,ha,rfl⟩ | rfl)
    · exact .inl ⟨tag A a, (proj A a).symm ▸ ha, fun i => Fin.elim0 i⟩
    · exact .inr ⟨other A, fun i => congrFun (disjLeft_mkDisj_box tagOne
        (fun _ : Fin A.arity => (tagZero : M)) (fun _ : Fin 0 => tagZero)).down i,
        Formula.realize_top.mpr trivial⟩

omit [Nontrivial M] in
lemma build (A B : DefSet L M)
    (G : L.Formula (M ⊕ (Fin A.arity ⊕ Fin B.arity)))
    (f : (Fin A.arity → M) → (Fin B.arity → M))
    (hg : ∀ x y, G.Realize (Sum.elim id (Sum.elim x y)) ↔ y = f x)
    (hm : ∀ x ∈ A.ext, f x ∈ B.ext)
    (hu : ∀ y ∈ B.ext, ∃! x, x ∈ A.ext ∧ y = f x) :
    Nonempty (DefBijection A B) := by
  let H := A.formula.relabel (Sum.elim Sum.inl
    (fun i => Sum.inr (Sum.inl i : Fin A.arity ⊕ Fin B.arity))) ⊓ G
  have hh (x : Fin A.arity → M) (y : Fin B.arity → M) :
      H.Realize (Sum.elim id (Sum.elim x y)) ↔ x ∈ A.ext ∧ y = f x := by
    unfold H
    rw [Formula.realize_inf, hg, Formula.realize_relabel]
    apply and_congr_left
    intro _
    change _ ↔ A.formula.Realize (Sum.elim id x)
    apply Iff.of_eq
    apply congrArg (fun v => A.formula.Realize v)
    funext s
    cases s <;> rfl
  refine ⟨⟨H,fun x y h => ((hh x y).mp h).1,?_,?_,?_⟩⟩
  · intro x y h
    obtain ⟨hx,rfl⟩ := (hh x y).mp h
    exact hm x hx
  · intro x hx
    exact ⟨_,(hh x _).mpr ⟨hx,rfl⟩,fun y h => ((hh x y).mp h).2⟩
  · intro y hy
    simp only [hh]
    exact hu y hy

lemma strip (A : DefSet L M) :
    Nonempty (DefBijection (erasePoint (plus A) (pt A)) A) := by
  have mem (x : Fin (plus A).arity → M) :
      x ∈ (erasePoint (plus A) (pt A)).ext ↔ ∃ a ∈ A.ext, x = incl A a := by
    rw [memErase, casesPlus]
    exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨.inl h, by
      obtain ⟨a,_,rfl⟩ := h
      exact distinct A a⟩⟩
  refine build _ _ (eqVars (fun i => Sum.inr (Sum.inr i))
    (fun i => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.castAdd 0 i))))) disjLeft ?_ ?_ ?_
  · intro x y
    rw [vars, funext_iff]
    rfl
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := (mem x).mp hx
    rwa [proj]
  · intro y hy
    refine ⟨incl A y, ⟨(mem _).mpr ⟨y,hy,rfl⟩,(proj A y).symm⟩,?_⟩
    rintro x ⟨hx,h⟩
    obtain ⟨a,ha,rfl⟩ := (mem x).mp hx
    rw [h,proj]

lemma splitPt (A : DefSet L M) (a : Fin A.arity → M) (ha : a ∈ A.ext) :
    Nonempty (DefBijection (plus (erasePoint A a)) A) := by
  classical
  let B := erasePoint A a
  let f := fun x : Fin (plus B).arity → M => if x 0 = tagZero then disjLeft x else a
  have fi (b : Fin B.arity → M) : f (incl B b) = b := by simp [f,tag,proj]
  have fp : f (pt B) = a := by
    simp [f,other,(tagZero_ne_tagOne_box (M := M)).down.symm]
    rfl
  let T : L.Formula (M ⊕ (Fin (plus B).arity ⊕ Fin A.arity)) :=
    (Term.var (Sum.inr (Sum.inl 0))).equal (Term.var (Sum.inl tagZero))
  refine build (plus B) A ((T ⊓ eqVars (fun i => Sum.inr (Sum.inr i))
    (fun i => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.castAdd 0 i))))) ⊔
    (T.not ⊓ eqVars (fun i => Sum.inr (Sum.inr i)) (fun i => Sum.inl (a i)))) f ?_ ?_ ?_
  · intro x y
    simp only [T,Formula.realize_sup,Formula.realize_inf,Formula.realize_not,
      Formula.realize_equal,Term.realize_var,vars,Sum.elim_inr,Sum.elim_inl,id_eq]
    by_cases h : x 0 = tagZero <;> simp [f,h,funext_iff,unitSet]
    exact funext_iff.symm
  · intro x hx
    rcases (casesPlus B x).mp hx with ⟨b,hb,rfl⟩ | rfl
    · rw [fi]
      exact ((memErase A a b).mp hb).1
    · rwa [fp]
  · intro y hy
    by_cases h : y = a
    · subst y
      refine ⟨pt B,⟨(casesPlus B _).mpr (.inr rfl),fp.symm⟩,?_⟩
      rintro x ⟨hx,e⟩
      rcases (casesPlus B x).mp hx with ⟨b,hb,rfl⟩ | rfl
      · rw [fi] at e
        exact absurd e.symm ((memErase A a b).mp hb).2
      · rfl
    · refine ⟨incl B y,⟨(casesPlus B _).mpr (.inl ⟨y,(memErase A a y).mpr ⟨hy,h⟩,rfl⟩),
        (fi y).symm⟩,?_⟩
      rintro x ⟨hx,e⟩
      rcases (casesPlus B x).mp hx with ⟨b,hb,rfl⟩ | rfl
      · rw [e,fi]
      · exact absurd (e.trans fp) h

lemma remove (A : DefSet L M) (a : Fin A.arity → M) (ha : a ∈ A.ext) :
    classOf A = classOf (erasePoint A a) + 1 :=
  (same (splitPt A a ha)).symm.trans (addC _ _)

lemma trivialRing : Subsingleton (K₀ L M) ↔
    ∃ (A : DefSet L M) (a : Fin A.arity → M),
      a ∈ A.ext ∧ Nonempty (DefBijection A (erasePoint A a)) := by
  constructor
  · intro h
    have e : pair (1 : K0Monoid L M) 0 = pair 0 0 := h.elim _ _
    obtain ⟨z,hz⟩ := Quotient.exact e
    change (1 : K0Monoid L M) + 0 + z = 0 + 0 + z at hz
    rw [add_zero,zero_add,zero_add,add_comm] at hz
    obtain ⟨A,rfl⟩ := Quotient.exists_rep z
    have eq : q (plus A) = q A := hz
    obtain ⟨f⟩ := (show Nonempty (DefBijection (plus A) A) from Quotient.exact eq)
    obtain ⟨g⟩ := strip A
    exact ⟨plus A,pt A,(casesPlus A _).mpr (.inr rfl),⟨f.trans g.symm⟩⟩
  · rintro ⟨A,a,ha,h⟩
    apply subsingleton_of_zero_eq_one
    exact add_left_cancel ((add_zero _).trans ((same h).symm.trans (remove A a ha)))

lemma successor : Subsingleton (K₀ succLang ℕ) := by
  let A := univSet succLang ℕ
  let z : Fin A.arity → ℕ := fun _ => 0
  have allmem (x : Fin A.arity → ℕ) : x ∈ A.ext := Formula.realize_top.mpr trivial
  refine trivialRing.mpr ⟨A,z,allmem z,?_⟩
  let _ : NeZero A.arity := inferInstanceAs (NeZero 1)
  let _ : NeZero (erasePoint A z).arity := inferInstanceAs (NeZero 1)
  let _ : Subsingleton (Fin A.arity) := inferInstanceAs (Subsingleton (Fin 1))
  let _ : Subsingleton (Fin (erasePoint A z).arity) := inferInstanceAs (Subsingleton (Fin 1))
  let S : succLang.Functions 1 := ()
  refine build A (erasePoint A z)
    ((Term.var (Sum.inr (Sum.inr 0))).equal
      (Term.func S (fun _ => Term.var (Sum.inr (Sum.inl 0)))))
    (fun x i => (x i).succ) ?_ ?_ ?_
  · intro x y
    change y 0 = (x 0).succ ↔ y = _
    exact ⟨fun h => funext fun i => by rw [show i = 0 from Subsingleton.elim _ _]; exact h,
      fun h => congrFun h 0⟩
  · intro x _
    exact (memErase A z _).mpr ⟨allmem _,fun h => Nat.succ_ne_zero _ (congrFun h 0)⟩
  · intro y hy
    have hn := ((memErase A z y).mp hy).2
    refine ⟨fun i => (y i).pred,⟨allmem _,funext fun i => ?_⟩,?_⟩
    · exact (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (fun e => hn
        (funext fun j => by rw [show j = i from Subsingleton.elim _ _]; exact e)))).symm
    · rintro x ⟨_,rfl⟩
      rfl

def bijEquiv {A B : DefSet L M} (f : DefBijection A B) : A.ext ≃ B.ext := by
  let g (x : A.ext) := (f.left_unique x.val x.property).exists.choose
  have hg (x : A.ext) := (f.left_unique x.val x.property).exists.choose_spec
  refine Equiv.ofBijective (fun x => ⟨g x,f.graph_mem_right _ _ (hg x)⟩) ⟨?_,?_⟩
  · intro x y h
    have e : g x = g y := congrArg Subtype.val h
    have t : f.graph.Realize (Sum.elim id (Sum.elim x.val (g x))) := hg x
    rw [e] at t
    exact Subtype.ext ((f.right_unique _ (f.graph_mem_right _ _ (hg y))).unique t (hg y))
  · intro y
    obtain ⟨x,hx,_⟩ := f.right_unique y.val y.property
    let a : A.ext := ⟨x,f.graph_mem_left _ _ hx⟩
    exact ⟨a,Subtype.ext ((f.left_unique x a.property).unique (hg a) hx)⟩

def count (L : FirstOrder.Language.{0,0}) (M : Type) [L.Structure M] [Nontrivial M]
    [Finite M] : WeakEulerChar L M ℤ where
  toFun A := Nat.card A.ext
  map_empty := by
    let _ : IsEmpty (emptySet L M).ext := ⟨fun x => x.property⟩
    simp
  map_unit := by
    let _ : Unique (unitSet L M).ext :=
      ⟨⟨⟨Fin.elim0,Formula.realize_top.mpr trivial⟩⟩,fun x =>
        Subtype.ext (funext fun i => Fin.elim0 i)⟩
    simp
  map_bijection := by
    rintro A B ⟨f⟩
    rw [Nat.card_congr (bijEquiv f)]
  map_disjUnion A B := by rw [Nat.card_congr (disjExtEquiv A B), Nat.card_sum, Nat.cast_add]
  map_prodSet A B := by rw [Nat.card_congr (prodExtEquiv A B), Nat.card_prod, Nat.cast_mul]

lemma generated (h : ∀ A : DefSet L M, ∃ n : ℤ, classOf A = n) :
    ∀ x : K₀ L M, ∃ n : ℤ, x = n := by
  intro x
  obtain ⟨A,B,rfl⟩ := rep x
  obtain ⟨m,hm⟩ := h A
  obtain ⟨n,hn⟩ := h B
  exact ⟨m-n,by rw [hm,hn,Int.cast_sub]⟩

lemma finiteCase [Finite M] : Nonempty (K₀ L M ≃+* ℤ) ∧ Infinite (K₀ L M) := by
  obtain ⟨f,hf,_⟩ := universal (count L M)
  have hc (A : DefSet L M) : f (classOf A) = (Nat.card A.ext : ℤ) := hf A
  have aux (n : ℕ) (A : DefSet L M) (h : Nat.card A.ext = n) :
      ∃ m : ℤ, classOf A = m := by
    induction n generalizing A with
    | zero =>
      have he : IsEmpty A.ext := by
        by_contra! hn
        have := Nat.card_pos (α := A.ext)
        omega
      have b : DefBijection A (emptySet L M) :=
        { graph := ⊥
          graph_mem_left := fun _ _ h => False.elim h
          graph_mem_right := fun _ _ h => False.elim h
          left_unique := fun x hx => (he.false ⟨x,hx⟩).elim
          right_unique := fun _ h => False.elim h }
      exact ⟨0,by rw [Int.cast_zero]; exact same ⟨b⟩⟩
    | succ n ih =>
      obtain ⟨⟨a,ha⟩⟩ := Nat.card_pos_iff.mp (show 0 < Nat.card A.ext by omega) |>.1
      have t := congrArg f (remove A a ha)
      rw [hc,map_add,hc,map_one] at t
      obtain ⟨m,hm⟩ := ih (erasePoint A a) (by omega)
      exact ⟨m+1,by rw [remove A a ha,hm,Int.cast_add,Int.cast_one]⟩
  have gen := generated (fun A : DefSet L M => aux _ A rfl)
  have inj : Function.Injective f := by
    intro x y
    obtain ⟨m,rfl⟩ := gen x
    obtain ⟨n,rfl⟩ := gen y
    intro h
    rw [map_intCast,map_intCast] at h
    exact congrArg (fun z : ℤ => (z : K₀ L M)) (by simpa using h)
  let e := RingEquiv.ofBijective f ⟨inj,fun n => ⟨n,by simp⟩⟩
  exact ⟨⟨e⟩,Infinite.of_injective _ e.symm.injective⟩

lemma two [Nontrivial (K₀ L M)] (h : (2 : K₀ L M) = 0)
    (g : ∀ A : DefSet L M, ∃ n : ℤ, classOf A = n) :
    Nonempty (K₀ L M ≃+* ZMod 2) := by
  have : CharP (K₀ L M) 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h)
  let f := ZMod.castHom (dvd_refl 2) (K₀ L M)
  have sur : Function.Surjective f := by
    intro x
    obtain ⟨n,rfl⟩ := generated g x
    exact ⟨n,map_intCast f n⟩
  exact ⟨(RingEquiv.ofBijective f ⟨ZMod.castHom_injective _,sur⟩).symm⟩

end
end Helpers

open Helpers

theorem OMA.solution : type_of% @OMA.S_mo_149226.main := by
  refine ⟨fun _ _ _ _ _ _ χ => universal χ, fun _ _ _ _ => trivialRing,
    successor, fun _ _ _ _ _ => finiteCase, ?_, ?_⟩
  · intro L M s t
    rw [← trivialRing,not_subsingleton_iff_nontrivial]
    constructor
    · rintro ⟨e⟩
      refine ⟨e.symm.injective.nontrivial, e.injective ?_, fun A => ?_⟩
      · rw [map_ofNat,map_zero]
        decide
      · have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        simpa using h (e (classOf A))
    · rintro ⟨nt,h,g⟩
      apply two h
      intro A
      rcases g A with z | u
      · exact ⟨0,by simpa using z⟩
      · exact ⟨1,by simpa using u⟩
  · intro L M s t a b ne h k
    let A := univSet L M
    have ha : a ∈ A.ext := Formula.realize_top.mpr trivial
    have hb : b ∈ (erasePoint A a).ext :=
      (memErase A a b).mpr ⟨Formula.realize_top.mpr trivial,ne.symm⟩
    have eq : classOf A = classOf (erasePoint (erasePoint A a) b) := same h
    have ch : (2 : K₀ L M) = 0 := by
      have u := remove A a ha
      rw [remove (erasePoint A a) b hb,add_assoc,one_add_one_eq_two,← eq] at u
      exact add_left_cancel (u.symm.trans (add_zero _).symm)
    refine ⟨ch,by rw [pow_two,← mulC]; exact (same k).symm,?_⟩
    rintro ⟨g,m⟩
    rcases subsingleton_or_nontrivial (K₀ L M) with ht | ht
    · exact .inl ht
    right
    apply two ch
    intro B
    obtain ⟨c,d,hcd⟩ := g B
    rcases m with z | u
    · exact ⟨c,by rw [hcd,z,mul_zero,add_zero]⟩
    · exact ⟨c+d,by rw [hcd,u,mul_one,Int.cast_add]⟩
