import OMAStatements.S_mo_270440
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card

open OMA.S_mo_270440

namespace RealizationProof

open SimplexMap

variable {a b m n k : Nat} {X Y Z : SimpSet}

lemma smext {f g : SimplexMap m n} (h : ∀ i, f.toFun i = g.toFun i) : f = g := by
  cases f
  cases g
  congr
  funext i
  exact h i

lemma mext {f g : SimpSetMap X Y} (h : ∀ j x, f.app j x = g.app j x) : f = g := by
  cases f
  cases g
  congr
  funext j x
  exact h j x

lemma ev {f g : SimpSetMap X Y} (h : f = g) (j : Nat) (x : X.level j) :
    f.app j x = g.app j x := congrArg (fun t : SimpSetMap X Y => t.app j x) h

lemma mc (D : CosimpSimpSet) (g : SimplexMap m n) (f : SimplexMap a m)
    (j : Nat) (x : (D.obj a).level j) :
    (D.map (comp g f)).app j x = (D.map g).app j ((D.map f).app j x) :=
  ev (D.map_comp g f) j x

def collapse : SimplexMap 1 0 := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
def d₀ : SimplexMap 0 1 := face 0
def d₁ : SimplexMap 0 1 := face 1

lemma single (i j : Fin 1) : i = j := Fin.ext (by omega)

lemma unique0 (f g : SimplexMap m 0) : f = g :=
  smext fun _ => single _ _

lemma sep (x : Fin 1) : d₀.toFun x ≠ d₁.toFun x := by
  rw [single x 0]
  decide

lemma unaug (D : CosimpSimpSet) : IsUnaugmentable D ↔ EmptyEqualizer D := by
  constructor
  · intro h j x e
    cases h j (.inl x) (.inr x) e
  intro h j u v e
  have retr (f : SimplexMap 0 1) (x : (D.obj 0).level j) :
      (D.map collapse).app j ((D.map f).app j x) = x := by
    rw [← mc, unique0 (comp collapse f) (SimplexMap.id 0), D.map_id]
    rfl
  have aux (f g : SimplexMap 0 1) (x y : (D.obj 0).level j)
      (w : (D.map f).app j x = (D.map g).app j y) : x = y :=
    (retr f x).symm.trans ((congrArg ((D.map collapse).app j) w).trans (retr g y))
  cases u with
  | inl x =>
    cases v with
    | inl y => exact congrArg Sum.inl (aux d₀ d₀ x y e)
    | inr y =>
      have := aux d₀ d₁ x y e
      subst y
      exact (h j x e).elim
  | inr x =>
    cases v with
    | inl y =>
      have := aux d₁ d₀ x y e
      subst y
      exact (h j x e.symm).elim
    | inr y => exact congrArg Sum.inr (aux d₁ d₁ x y e)

def rep (D : CosimpSimpSet) (n : Nat) :
    SimpSetIso (Realize (stdSimplex n) D) (D.obj n) where
  toFun :=
    { app := fun j => Quot.lift (fun g => (D.map g.2.1).app j g.2.2) (by
        intro _ _ h
        cases h with
        | step f x u => exact mc D x f j u)
      nat := by
        intro i j f q
        induction q using Quot.ind with
        | _ g => exact (D.map g.2.1).nat f g.2.2 }
  invFun :=
    { app := fun j x => Quot.mk (RealizeRel (stdSimplex n) D j) ⟨n, SimplexMap.id n, x⟩
      nat := fun _ _ => rfl }
  left_inv := by
    apply mext
    intro j q
    induction q using Quot.ind with
    | _ g =>
      exact (Quot.sound (RealizeRel.step (X := stdSimplex n) (D := D) (k := j)
        g.2.1 (SimplexMap.id n) g.2.2)).symm
  right_inv := mext fun j x => ev (D.map_id n) j x

lemma repLeft (D : CosimpSimpSet) {m n : Nat} (f : SimplexMap m n) :
    SimpSetMap.comp (rep D n).toFun (realizeMapLeft (stdSimplexMap f) D) =
      SimpSetMap.comp (D.map f) (rep D m).toFun := by
  apply mext
  intro j q
  induction q using Quot.ind with
  | _ g => exact mc D f g.2.1 j g.2.2

lemma repRight {A B : CosimpSimpSet} (g : CosimpSimpMap A B) (n : Nat) :
    SimpSetMap.comp (rep B n).toFun (realizeMapRight (stdSimplex n) g) =
      SimpSetMap.comp (g.app n) (rep A n).toFun := by
  apply mext
  intro j q
  induction q using Quot.ind with
  | _ p => exact (ev (g.nat p.2.1) j p.2.2).symm

abbrev Face (m n : Nat) := {i : SimplexMap m n // m < n ∧ i.IsStrictMono}
abbrev Bd (m n : Nat) := {s : SimplexMap m n // ¬ Function.Surjective s.toFun}

def bd (i : Face m n) : Bd m n :=
  ⟨i.val, fun h => by
    have := Fintype.card_le_of_surjective _ h
    simp only [Fintype.card_fin] at this
    exact (Nat.not_le_of_lt i.property.1) (Nat.le_of_succ_le_succ this)⟩

structure Factor (s : Bd m n) where
  dim : Nat
  inc : Face dim n
  epi : SimplexMap m dim
  onto : Function.Surjective epi.toFun
  fac : comp inc.val epi = s.val

noncomputable def factor (s : Bd m n) : Factor s := by
  let S := Finset.univ.image s.val.toFun
  have mem (i) : s.val.toFun i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have pos : 0 < S.card := Finset.card_pos.mpr ⟨_, mem 0⟩
  let d := S.card - 1
  let e : Fin (d + 1) ≃o S := S.orderIsoOfFin (Nat.sub_add_cancel pos).symm
  let p : SimplexMap m d :=
    ⟨fun i => e.symm ⟨s.val.toFun i, mem i⟩,
      fun i j h => e.symm.monotone (show (⟨_, mem i⟩ : S) ≤ ⟨_, mem j⟩ from s.val.mono i j h)⟩
  let t : SimplexMap d n := ⟨fun i => (e i).val, fun _ _ h => e.monotone h⟩
  have ht : StrictMono t.toFun := fun _ _ h => e.strictMono h
  have fac : comp t p = s.val := smext fun i =>
    congrArg Subtype.val (e.apply_symm_apply (⟨_, mem i⟩ : S))
  have onto : Function.Surjective p.toFun := by
    intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e j).property
    exact ⟨i, e.injective ((e.apply_symm_apply (⟨_, mem i⟩ : S)).trans (Subtype.ext hi))⟩
  have small : d < n := by
    have hn : ¬ Function.Surjective t.toFun := by
      intro h
      apply s.property
      rw [← fac]
      exact h.comp onto
    have := Fintype.card_lt_of_injective_not_surjective _ ht.injective hn
    simp only [Fintype.card_fin] at this
    exact Nat.lt_of_succ_lt_succ this
  exact ⟨d, ⟨t, small, fun _ _ h => ht h⟩, p, onto, fac⟩

-- Compare the image with any proper face through which the simplex factors.
lemma compareFace (s : Bd m n) (i : Face a n) (p : SimplexMap m a)
    (hp : comp i.val p = s.val) :
    ∃ t : SimplexMap (factor s).dim a, t.IsStrictMono ∧
      comp i.val t = (factor s).inc.val ∧ comp t (factor s).epi = p := by
  let F := factor s
  have hi : StrictMono i.val.toFun := fun _ _ h => i.property.2 _ _ h
  have hf : StrictMono F.inc.val.toFun := fun _ _ h => F.inc.property.2 _ _ h
  have eq (x) : i.val.toFun (p.toFun x) = F.inc.val.toFun (F.epi.toFun x) :=
    congrFun (congrArg SimplexMap.toFun (hp.trans F.fac.symm)) x
  let r := Function.surjInv F.onto
  let u := p.toFun ∘ r
  have hu (j) : i.val.toFun (u j) = F.inc.val.toFun j :=
    (eq (r j)).trans (congrArg F.inc.val.toFun (Function.surjInv_eq F.onto j))
  have hs : StrictMono u := by
    intro x y h
    apply hi.lt_iff_lt.mp
    rw [hu, hu]
    exact hf h
  exact ⟨⟨u, fun _ _ h => hs.monotone h⟩, fun _ _ h => hs h, smext hu,
    smext fun x => hi.injective ((hu _).trans (eq x).symm)⟩

variable (D : CosimpSimpSet)

def lat (i : Face m n) (u : (D.obj m).level k) : (LatchingObj n D).level k :=
  Quot.mk (LatchingRel n D k) ⟨m, i, u⟩

noncomputable def norm (s : Bd m n) (u : (D.obj m).level k) : (LatchingObj n D).level k :=
  lat D (factor s).inc ((D.map (factor s).epi).app k u)

lemma normEq (s : Bd m n) (i : Face a n) (p : SimplexMap m a)
    (hp : comp i.val p = s.val) (u : (D.obj m).level k) :
    norm D s u = lat D i ((D.map p).app k u) := by
  obtain ⟨t, ht, he, h⟩ := compareFace s i p hp
  rw [← h, mc]
  exact Quot.sound (LatchingRel.step (D := D) (k := k) (factor s).inc i t ht he
    ((D.map (factor s).epi).app k u))

noncomputable def toLat (n : Nat) :
    SimpSetMap (Realize (boundarySimplex n) D) (LatchingObj n D) where
  app := fun j => Quot.lift (fun g => norm D (k := j) g.2.1 g.2.2) (by
    intro _ _ h
    cases h with
    | step f s u =>
      let F := factor s
      have hp : comp F.inc.val (comp F.epi f) = comp s.val f :=
        congrArg (fun z => comp z f) F.fac
      have w := normEq D (k := j) ((boundarySimplex n).reindex f s)
        F.inc (comp F.epi f) hp u
      rw [mc] at w
      exact w)
  nat := by
    intro j l f q
    induction q using Quot.ind with
    | _ g =>
      let F := factor g.2.1
      exact congrArg (fun u => lat D (k := j) F.inc u) ((D.map F.epi).nat f g.2.2)

def fromLat (n : Nat) :
    SimpSetMap (LatchingObj n D) (Realize (boundarySimplex n) D) where
  app := fun j => Quot.lift
    (fun g => Quot.mk (RealizeRel (boundarySimplex n) D j) ⟨g.1, bd g.2.1, g.2.2⟩) (by
      intro _ _ h
      cases h with
      | step i l f _ he u =>
        have w : (boundarySimplex n).reindex f (bd l) = bd i := Subtype.ext he
        have r := Quot.sound (RealizeRel.step (X := boundarySimplex n) (D := D)
          (k := j) f (bd l) u)
        rw [w] at r
        exact r)
  nat := by
    intro j l f q
    induction q using Quot.ind with
    | _ _ => rfl

noncomputable def boundaryIso (n : Nat) :
    SimpSetIso (Realize (boundarySimplex n) D) (LatchingObj n D) where
  toFun := toLat D n
  invFun := fromLat D n
  left_inv := by
    apply mext
    intro j q
    induction q using Quot.ind with
    | _ g =>
      let F := factor g.2.1
      have w : (boundarySimplex n).reindex F.epi (bd F.inc) = g.2.1 := Subtype.ext F.fac
      have r := Quot.sound (RealizeRel.step (X := boundarySimplex n) (D := D)
        (k := j) F.epi (bd F.inc) g.2.2)
      rw [w] at r
      exact r.symm
  right_inv := by
    apply mext
    intro j q
    induction q using Quot.ind with
    | _ g =>
      have w := normEq D (k := j) (bd g.2.1) g.2.1 (SimplexMap.id g.1) rfl g.2.2
      rw [D.map_id] at w
      exact w

lemma comm (n : Nat) :
    SimpSetMap.comp (latchingMap n D) (boundaryIso D n).toFun =
      SimpSetMap.comp (rep D n).toFun (realizeMapLeft (boundaryIncl n) D) := by
  apply mext
  intro j q
  induction q using Quot.ind with
  | _ g =>
    let F := factor g.2.1
    change (D.map F.inc.val).app j ((D.map F.epi).app j g.2.2) = (D.map g.2.1.val).app j g.2.2
    rw [← mc, F.fac]

lemma skReedy : IsReedyCofibrant sk0Simplex := by
  intro n j q r
  induction q using Quot.ind with
  | _ g =>
    induction r using Quot.ind with
    | _ l =>
      intro e
      change g.2.1.val.toFun g.2.2 = l.2.1.val.toFun l.2.2 at e
      have strict {b : Nat} (f : SimplexMap 0 b) : f.IsStrictMono := by
        intro x y h
        rw [single x y] at h
        exact (lt_irrefl _ h).elim
      let i : Face 0 n := ⟨vertex (g.2.1.val.toFun g.2.2),
        Nat.zero_lt_of_lt g.2.1.property.1, strict _⟩
      have h₁ := Quot.sound (LatchingRel.step (D := sk0Simplex) (k := j)
        i g.2.1 (vertex g.2.2) (strict _) rfl (0 : Fin 1))
      have h₂ := Quot.sound (LatchingRel.step (D := sk0Simplex) (k := j)
        i l.2.1 (vertex l.2.2) (strict _) (smext fun _ => e.symm) (0 : Fin 1))
      exact h₁.symm.trans h₂

lemma stdReedy : IsReedyCofibrant cosimpStdSimplex := by
  intro n j q r
  induction q using Quot.ind with
  | _ g =>
    induction r using Quot.ind with
    | _ l =>
      intro e
      let s : Bd j n := (boundarySimplex n).reindex g.2.2 (bd g.2.1)
      have h₁ := normEq cosimpStdSimplex (k := j) s g.2.1 g.2.2 rfl (SimplexMap.id j)
      have h₂ := normEq cosimpStdSimplex (k := j) s l.2.1 l.2.2 e.symm (SimplexMap.id j)
      exact h₁.symm.trans h₂

def meet (x t : SimplexMap k 1) : SimplexMap k 1 :=
  ⟨fun i => min (x.toFun i) (t.toFun i),
    fun i j h => min_le_min (show x.toFun i ≤ x.toFun j from x.mono i j h)
      (show t.toFun i ≤ t.toFun j from t.mono i j h)⟩

def contract : SimpHomotopyEquiv (stdSimplex 0) (stdSimplex 1) where
  toFun := stdSimplexMap d₁
  invFun := stdSimplexMap collapse
  left_homotopy :=
    { homotopy := fun _ x _ => x
      nat := fun _ _ _ => rfl
      at_zero := fun _ _ => unique0 _ _
      at_one := fun _ _ => rfl }
  right_homotopy :=
    { homotopy := fun _ x t => meet x t
      nat := fun _ _ _ => rfl
      at_zero := fun j x => smext fun i =>
        show min (x.toFun i) (0 : Fin 2) = 0 from min_eq_right (Fin.zero_le _)
      at_one := fun j x => smext fun i =>
        show min (x.toFun i) (1 : Fin 2) = x.toFun i from
          min_eq_left (Nat.le_of_lt_succ (x.toFun i).isLt) }

lemma piComp (g : SimpSetMap Y Z) (f : SimpSetMap X Y) :
    pi0Map (SimpSetMap.comp g f) = pi0Map g ∘ pi0Map f := by
  funext q
  induction q using Quot.ind with
  | _ _ => rfl

lemma piId (X : SimpSet) : pi0Map (SimpSetMap.id X) = _root_.id := by
  funext q
  induction q using Quot.ind with
  | _ _ => rfl

lemma piHom {f g : SimpSetMap X Y} (H : SimpHomotopy f g) : pi0Map f = pi0Map g := by
  funext q
  induction q using Quot.ind with
  | _ x =>
    apply Quot.sound
    refine ⟨H.homotopy 1 (X.reindex collapse x) (SimplexMap.id 1), ?_, ?_⟩
    · refine (H.nat d₁ _ _).symm.trans ?_
      have e : comp (SimplexMap.id 1) d₁ = constZero 0 :=
        smext fun i => by rw [single i 0]; rfl
      rw [← X.reindex_comp, unique0 (comp collapse d₁) (SimplexMap.id 0), X.reindex_id, e]
      exact H.at_zero 0 x
    · refine (H.nat d₀ _ _).symm.trans ?_
      have e : comp (SimplexMap.id 1) d₀ = constOne 0 :=
        smext fun i => by rw [single i 0]; rfl
      rw [← X.reindex_comp, unique0 (comp collapse d₀) (SimplexMap.id 0), X.reindex_id, e]
      exact H.at_one 0 x

lemma piBij (f : SimpSetMap X Y) (g : SimpSetMap Y X)
    (l : pi0Map (SimpSetMap.comp g f) = pi0Map (SimpSetMap.id X))
    (r : pi0Map (SimpSetMap.comp f g) = pi0Map (SimpSetMap.id Y)) :
    Function.Bijective (pi0Map f) := by
  rw [piComp, piId] at l r
  exact Function.bijective_iff_has_inverse.mpr ⟨pi0Map g, congrFun l, congrFun r⟩

lemma piIso (e : SimpSetIso X Y) : Function.Bijective (pi0Map e.toFun) :=
  piBij e.toFun e.invFun (congrArg pi0Map e.left_inv) (congrArg pi0Map e.right_inv)

lemma transfer (f : SimplexMap m n)
    (h : IsBijective (pi0Map (realizeMapLeft (stdSimplexMap f) D))) :
    Function.Bijective (pi0Map (D.map f)) := by
  apply (Function.Bijective.of_comp_iff _ (piIso (rep D m))).mp
  rw [← piComp, ← repLeft, piComp]
  exact (piIso (rep D n)).comp h

lemma obstruction (h : ∀ (j : Nat) (v : Fin (j + 1)),
    IsBijective (pi0Map (realizeMapLeft (stdSimplexMap (vertex v)) D)))
    {m n : Nat} (f : SimplexMap m n) : IsBijective (pi0Map (D.map f)) := by
  change Function.Bijective (pi0Map (D.map f))
  apply (Function.Bijective.of_comp_iff _ (transfer D (vertex (0 : Fin (m + 1))) (h m 0))).mp
  rw [← piComp, ← D.map_comp]
  exact transfer D (vertex (f.toFun 0)) (h n (f.toFun 0))

lemma failure : ¬ IsBijective (pi0Map (realizeMapLeft (stdSimplexMap d₁) sk0Simplex)) := by
  intro h
  let readVertex : pi0 (sk0Simplex.obj 1) → Fin 2 :=
    Quot.lift (fun x => x) (fun _ _ ⟨_, a, b⟩ => a.symm.trans b)
  obtain ⟨q, w⟩ := (transfer sk0Simplex d₁ h).2
    (Quot.mk (SimpEdge (sk0Simplex.obj 1)) (1 : Fin 2))
  induction q using Quot.ind with
  | _ x =>
    have e : d₁.toFun x = (1 : Fin 2) := congrArg readVertex w
    rw [single x 0] at e
    exact (by decide : d₁.toFun 0 ≠ (1 : Fin 2)) e

def unitIso (X : SimpSet) : SimpSetIso (Realize X cosimpStdSimplex) X where
  toFun :=
    { app := fun j => Quot.lift (fun g => X.reindex g.2.2 g.2.1) (by
        intro _ _ h
        cases h with
        | step f x t => exact (X.reindex_comp f t x).symm)
      nat := by
        intro i j f q
        induction q using Quot.ind with
        | _ g => exact X.reindex_comp g.2.2 f g.2.1 }
  invFun :=
    { app := fun j x => Quot.mk (RealizeRel X cosimpStdSimplex j) ⟨j, x, SimplexMap.id j⟩
      nat := fun {i j} f x => Quot.sound (RealizeRel.step (X := X) (D := cosimpStdSimplex)
        (k := i) f x (SimplexMap.id i)) }
  left_inv := by
    apply mext
    intro j q
    induction q using Quot.ind with
    | _ g => exact Quot.sound (RealizeRel.step (X := X) (D := cosimpStdSimplex)
        (k := j) g.2.2 g.2.1 (SimplexMap.id j))
  right_inv := mext fun _ x => X.reindex_id x

end RealizationProof

open RealizationProof

theorem OMA.solution : type_of% @OMA.S_mo_270440.main := by
  refine ⟨unaug, ⟨rep, repLeft, repRight, fun D n => ⟨boundaryIso D n, comm D n⟩⟩,
    ⟨(unaug _).mpr ?_, skReedy, fun _ x y _ => unique0 x y, ⟨contract, rfl⟩, failure, ?_⟩,
    obstruction, (unaug _).mpr ?_, stdReedy, ⟨unitIso, ?_⟩⟩
  · intro j x
    exact sep x
  · rintro ⟨h, e⟩
    have w := piBij h.toFun h.invFun (piHom h.left_homotopy) (piHom h.right_homotopy)
    rw [e] at w
    exact failure w
  · intro j x e
    exact sep (x.toFun 0) (congrFun (congrArg SimplexMap.toFun e) 0)
  · intro X Y f
    apply mext
    intro j q
    induction q using Quot.ind with
    | _ g => exact (f.nat g.2.2 g.2.1).symm
