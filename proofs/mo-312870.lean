import OMAStatements.S_mo_312870
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.EquivFin

open OMA.S_mo_312870
namespace CompactProof
universe u v

lemma bound {I : DirPoset.{v}} {A : Type*} (s : Finset A) (f : A → I.Idx) :
    ∃ j, ∀ x ∈ s, I.le (f x) j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨I.nonempty.some, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hx, hj⟩ := I.directed (f x) i
    refine ⟨j, fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact hx
    · exact I.trans (hi y h) hj

section
variable {O : Type u} {D : AddCat.{u,v} O} {I : DirPoset.{v}}
  {X : ChainCx D} {a b : Int} (hb : IsBounded D X a b)
  {F : ChainDirSys D I} {c : ChainCocone D F}
  (hc : ∀ n m, IsCompactAt D (X.obj n) (c.deg m))

lemma cz {A B C : O} (g : D.Hom B C) :
    D.comp g (D.zero A B) = D.zero A C := by
  have e := D.comp_add g (D.zero A B) (D.zero A B)
  rw [D.zero_add] at e
  have h := congrArg (D.add (D.neg (D.comp g (D.zero A B)))) e
  rw [← D.add_assoc, D.add_left_neg, D.zero_add] at h
  exact h.symm

lemma cn {A B C : O} (g : D.Hom B C) (f : D.Hom A B) :
    D.comp g (D.neg f) = D.neg (D.comp g f) := by
  have e := D.comp_add g f (D.neg f)
  rw [D.add_comm f, D.add_left_neg, cz] at e
  have h := congrArg (D.add (D.neg (D.comp g f))) e
  rw [← D.add_assoc, D.add_left_neg, D.zero_add, D.add_comm, D.zero_add] at h
  exact h.symm

include hb in
lemma outside {n : Int} (h : n < a ∨ b < n) {Y : O} (f g : D.Hom (X.obj n) Y) :
    f = g := by
  rw [← D.comp_id f, ← D.comp_id g, hb n h, cz, cz]

include hb hc in
lemma liftAll (t : Int) (s : Int → Int) (hs : ∀ n, s n = n+t) (m : Int → Int)
    (f : ∀ n, D.Hom (X.obj (s n)) (c.pt.obj (m n))) :
    ∃ i, ∃ g : ∀ n, D.Hom (X.obj (s n)) ((F.obj i).obj (m n)),
      ∀ n, D.comp ((c.ι i).map (m n)) (g n) = f n := by
  classical
  choose i g hg using fun n => (hc (s n) (m n)).1 (f n)
  dsimp only [ChainDirSys.deg] at g
  obtain ⟨j,hj⟩ := bound (I := I) (Finset.Icc (a-t) (b-t)) i
  refine ⟨j, ?_⟩
  suffices ∀ n, ∃ y : D.Hom (X.obj (s n)) ((F.obj j).obj (m n)),
      D.comp ((c.ι j).map (m n)) y = f n from Classical.skolem.mp this
  intro n
  by_cases hn : n ∈ Finset.Icc (a-t) (b-t)
  · refine ⟨D.comp ((F.map (hj n hn)).map (m n)) (g n), ?_⟩
    rw [← D.comp_assoc, c.comm]
    exact hg n
  · rw [Finset.mem_Icc] at hn
    exact ⟨D.zero _ _, outside hb (n := s n) (by rw [hs]; omega) _ _⟩

include hb hc in
lemma agree (t : Int) (s : Int → Int) (hs : ∀ n, s n = n+t) (m : Int → Int) (i : I.Idx)
    (f g : ∀ n, D.Hom (X.obj (s n)) ((F.obj i).obj (m n)))
    (e : ∀ n, D.comp ((c.ι i).map (m n)) (f n) = D.comp ((c.ι i).map (m n)) (g n)) :
    ∃ j, ∃ h : I.le i j, ∀ n,
      D.comp ((F.map h).map (m n)) (f n) = D.comp ((F.map h).map (m n)) (g n) := by
  choose l hl he using fun n => (hc (s n) (m n)).2 i (f n) (g n) (e n)
  obtain ⟨k,hk⟩ := bound (I := I) (Finset.Icc (a-t) (b-t)) l
  obtain ⟨j,hij,hkj⟩ := I.directed i k
  refine ⟨j,hij,fun n => ?_⟩
  by_cases hn : n ∈ Finset.Icc (a-t) (b-t)
  · rw [F.map_trans (hl n) (I.trans (hk n hn) hkj), D.comp_assoc, D.comp_assoc]
    exact congrArg (D.comp _) (he n)
  · rw [Finset.mem_Icc] at hn
    exact outside hb (n := s n) (by rw [hs]; omega) _ _

include hb hc in
lemma pair (m : Int → Int) (i j : I.Idx)
    (f : ∀ n, D.Hom (X.obj n) ((F.obj i).obj (m n)))
    (g : ∀ n, D.Hom (X.obj n) ((F.obj j).obj (m n)))
    (e : ∀ n, D.comp ((c.ι i).map (m n)) (f n) = D.comp ((c.ι j).map (m n)) (g n)) :
    ∃ l, ∃ h : I.le i l, ∃ k : I.le j l, ∀ n,
      D.comp ((F.map h).map (m n)) (f n) = D.comp ((F.map k).map (m n)) (g n) := by
  obtain ⟨r,p,q⟩ := I.directed i j
  have aux := agree hb hc 0 id (fun n => (Int.add_zero n).symm) m r
  obtain ⟨l,h,hl⟩ := aux (fun n => D.comp ((F.map p).map (m n)) (f n))
    (fun n => D.comp ((F.map q).map (m n)) (g n)) (fun n => by
      rw [← D.comp_assoc, ← D.comp_assoc, c.comm p, c.comm q, e])
  refine ⟨l,I.trans p h,I.trans q h,fun n => ?_⟩
  rw [F.map_trans p h, F.map_trans q h, D.comp_assoc, D.comp_assoc, hl]

lemma extCh {Y : ChainCx D} {f g : ChainMap D X Y} (h : ∀ n, f.map n = g.map n) :
    f = g := by
  cases f
  cases g
  congr 1
  exact funext h

include hb hc in
lemma liftCh (f : ChainMap D X c.pt) :
    ∃ i, ∃ g : ChainMap D X (F.obj i), chainMapComp D (c.ι i) g = f := by
  have aux := liftAll hb hc 0 id (fun n => (Int.add_zero n).symm) (fun n => n)
  obtain ⟨i,g,hg⟩ := aux f.map
  have eq := agree hb hc 0 id (fun n => (Int.add_zero n).symm) (fun n => n+1) i
  obtain ⟨j,h,he⟩ := eq (fun n => D.comp ((F.obj i).d n) (g n))
    (fun n => D.comp (g (n+1)) (X.d n)) (fun n => by
      rw [← D.comp_assoc, ← (c.ι i).comm, D.comp_assoc, hg, ← D.comp_assoc _ (g _), hg, f.comm])
  refine ⟨j, ⟨fun n => D.comp ((F.map h).map n) (g n), fun n => ?_⟩, extCh (fun n => ?_)⟩
  · rw [← D.comp_assoc, (F.map h).comm, D.comp_assoc, he, D.comp_assoc]
  · dsimp only [chainMapComp]
    rw [← D.comp_assoc, c.comm, hg]

include hb hc in
lemma descend (i j : I.Idx) (f : ChainMap D X (F.obj i)) (g : ChainMap D X (F.obj j))
    (e : ChainHtpy D (chainMapComp D (c.ι i) f) (chainMapComp D (c.ι j) g)) :
    ColimKRel D X F ⟨i,f⟩ ⟨j,g⟩ := by
  obtain ⟨w, hw⟩ := e
  dsimp only [chainMapComp] at hw
  obtain ⟨k,z,hz⟩ := liftAll hb hc 1 (· + 1) (fun _ => rfl) (fun n => n) w
  obtain ⟨r,p,q⟩ := I.directed i j
  obtain ⟨s,u,v⟩ := I.directed r k
  let P := I.trans p u
  let Q := I.trans q u
  let y := fun n => D.comp ((F.map v).map n) (z n)
  have hy : ∀ n, D.comp ((c.ι s).map n) (y n) = w n := fun n => by
    unfold y
    rw [← D.comp_assoc, c.comm, hz]
  obtain ⟨l,h,hl⟩ := agree hb hc 1 (· + 1) (fun _ => rfl) (fun n => n+1) s
    (fun n => D.add (D.comp ((F.map P).map (n+1)) (f.map (n+1)))
      (D.neg (D.comp ((F.map Q).map (n+1)) (g.map (n+1)))))
    (fun n => D.add (D.comp ((F.obj s).d n) (y n)) (D.comp (y (n+1)) (X.d (n+1))))
    (fun n => by
      rw [D.comp_add, cn, ← D.comp_assoc, c.comm P, ← D.comp_assoc, c.comm Q, hw,
        D.comp_add, ← D.comp_assoc, ← (c.ι s).comm, D.comp_assoc, hy,
        ← D.comp_assoc _ (y _), hy])
  refine ⟨l,I.trans P h,I.trans Q h,fun n => D.comp ((F.map h).map n) (y n),fun n => ?_⟩
  dsimp only [chainMapComp]
  specialize hl n
  rw [D.comp_add, cn, D.comp_add, ← D.comp_assoc _ ((F.obj s).d n),
    ← (F.map h).comm, D.comp_assoc _ ((F.map h).map n), ← D.comp_assoc _ (y _)] at hl
  rw [F.map_trans P h, F.map_trans Q h, D.comp_assoc, D.comp_assoc]
  exact hl

include hb hc in
lemma kinj (α β : ColimKHom D X F) (e : colimKComp D X c α = colimKComp D X c β) :
    α = β := by
  classical
  choose i g hg using liftCh hb hc
  let inv : KHom D X c.pt → ColimKHom D X F :=
    Quot.lift (fun f => Quot.mk (ColimKRel D X F) ⟨i f,g f⟩)
      (fun f f' h => Quot.sound (descend hb hc _ _ _ _ (by rw [hg,hg]; exact h)))
  have left : ∀ x, inv (colimKComp D X c x) = x := by
    intro x
    refine Quot.inductionOn x ?_
    rintro ⟨j,f⟩
    let y := chainMapComp D (c.ι j) f
    apply Quot.sound
    apply descend hb hc (i y) j (g y) f
    rw [hg]
    refine ⟨fun _ => D.zero _ _, fun n => ?_⟩
    change D.add (y.map _) (D.neg (y.map _)) = _
    rw [D.add_comm, D.add_left_neg, cz, D.zero_add]
    have h := D.add_comp (D.zero _ (c.pt.obj (n+1))) (D.zero _ _) (X.d (n+1))
    rw [D.zero_add] at h
    have hh := congrArg (D.add (D.neg (D.comp (D.zero _ (c.pt.obj (n+1))) (X.d (n+1))))) h
    rw [← D.add_assoc, D.add_left_neg, D.zero_add] at hh
    exact hh
  exact (left α).symm.trans ((congrArg inv e).trans (left β))
end

lemma ev {V W : F2Vec.{v}} {f g : F2Lin V W} (e : f = g) (x : V.Carrier) :
    f.toFun x = g.toFun x := congrArg (fun t : F2Lin V W => t.toFun x) e

lemma linext {V W : F2Vec.{v}} {f g : F2Lin V W} (e : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f
  cases g
  congr 1
  exact funext e

lemma mz {V W : F2Vec.{v}} (f : F2Lin V W) : f.toFun V.zero = W.zero := by
  rw [← V.add_self V.zero, f.map_add, W.add_self]

section
variable {I : DirPoset.{v}} {F : DirSys Vect2Cat.{v} I} {c : Cocone Vect2Cat F}
  (hc : IsF2Colim c)

lemma push {i j : I.Idx} (h : I.le i j) (x : (F.obj i).Carrier) :
    (c.ι j).toFun ((F.map h).toFun x) = (c.ι i).toFun x := ev (c.comm h) x

lemma tr {i j k : I.Idx} (h : I.le i j) (p : I.le j k) (x : (F.obj i).Carrier) :
    (F.map (I.trans h p)).toFun x = (F.map p).toFun ((F.map h).toFun x) :=
  ev (F.map_trans h p) x

include hc in
lemma many {A : Type*} [Fintype A] (i : I.Idx) (f g : A → (F.obj i).Carrier)
    (e : ∀ x, (c.ι i).toFun (f x) = (c.ι i).toFun (g x)) :
    ∃ j, ∃ h : I.le i j, ∀ x, (F.map h).toFun (f x) = (F.map h).toFun (g x) := by
  choose l hl he using fun x => hc.2 i _ _ (e x)
  obtain ⟨k,hk⟩ := bound (I := I) Finset.univ l
  obtain ⟨j,p,q⟩ := I.directed i k
  refine ⟨j,p,fun x => ?_⟩
  have r := I.trans (hk x (Finset.mem_univ _)) q
  rw [tr (hl x) r, tr (hl x) r, he]

include hc in
lemma compact (V : F2Vec.{v}) (hv : IsFinDim2 V) : IsCompactAt Vect2Cat V c := by
  classical
  obtain ⟨n,e,d,ed,_⟩ := hv
  let : Finite (finVec2.{v} n).Carrier := by
    change Finite (ULift.{v} (Fin n → Bool))
    infer_instance
  let : Finite V.Carrier := Finite.of_injective e.toFun (Function.LeftInverse.injective
    (show Function.LeftInverse d.toFun e.toFun from ed))
  let := Fintype.ofFinite V.Carrier
  constructor
  · intro f
    choose i y hy using fun x => hc.1 (f.toFun x)
    obtain ⟨j,hj⟩ := bound (I := I) Finset.univ i
    let g := fun x => (F.map (hj x (Finset.mem_univ _))).toFun (y x)
    have hg : ∀ x, (c.ι j).toFun (g x) = f.toFun x := fun x =>
      (push _ _).trans (hy x)
    obtain ⟨k,h,hk⟩ := many hc j (fun x : V.Carrier × V.Carrier => g (V.add x.1 x.2))
      (fun x => (F.obj j).add (g x.1) (g x.2)) (fun x => by
        rw [hg, F2Lin.map_add, F2Lin.map_add, hg, hg])
    refine ⟨k, ⟨fun x => (F.map h).toFun (g x), fun a b => ?_⟩, linext (fun x => ?_)⟩
    · exact (hk (a,b)).trans ((F.map h).map_add _ _)
    · exact (push h (g x)).trans (hg x)
  · intro i f g e
    obtain ⟨j,h,hj⟩ := many hc i f.toFun g.toFun (ev e)
    exact ⟨j,h,linext hj⟩
end

def inc (m n : Nat) : F2Lin (finVec2.{v} m) (finVec2 n) :=
  if e : m = n then e ▸ (Vect2Cat.id (finVec2 m) : F2Lin (finVec2 m) (finVec2 m))
  else Vect2Cat.zero _ _

lemma same (m : Nat) : inc.{v} m m = Vect2Cat.id (finVec2 m) := by
  unfold inc
  rw [dif_pos rfl]

lemma mul {m n k : Nat} (h : m ≤ n) (p : n ≤ k) :
    Vect2Cat.comp (inc.{v} n k) (inc m n) = inc m k := by
  by_cases e : m = n
  · subst n
    rw [same, Vect2Cat.comp_id]
  · have ne : m ≠ k := by omega
    unfold inc
    rw [dif_neg e, dif_neg ne]
    exact cz _

def dim (i : natDirPoset.Idx) (n : Int) : Nat :=
  if -((i.down : Int)) ≤ n ∧ n ≤ (i.down : Int) then 1 else 0

lemma mono {i j : natDirPoset.Idx} (h : natDirPoset.le i j) (n : Int) :
    dim i n ≤ dim j n := by
  change i.down ≤ j.down at h
  unfold dim
  split_ifs <;> omega

lemma small (i : natDirPoset.Idx) (n : Int) : dim i n ≤ 1 := by
  unfold dim
  split <;> omega

def flat (f : Int → Nat) : ChainCx Vect2Cat.{v} where
  obj n := finVec2 (f n)
  d _ := Vect2Cat.zero _ _
  d_sq _ := rfl

def incl (f g : Int → Nat) : ChainMap Vect2Cat.{v} (flat f) (flat g) where
  map n := inc (f n) (g n)
  comm n := (cz (D := Vect2Cat) (A := finVec2 (f n)) (inc (f (n+1)) (g (n+1)))).symm

def sys : ChainDirSys Vect2Cat.{v} natDirPoset.{v} where
  obj i := flat (dim i)
  map := fun {i j} _ => incl (dim i) (dim j)
  map_refl i n := same (dim i n)
  map_trans h p n := (mul (mono h n) (mono p n)).symm

def cone : ChainCocone Vect2Cat.{v} sys.{v} where
  pt := flat (fun _ => 1)
  ι i := incl (dim i) (fun _ => 1)
  comm h n := mul (mono h n) (small _ _)

lemma fd (n : Nat) : IsFinDim2 (finVec2.{v} n) :=
  ⟨n,Vect2Cat.id _,Vect2Cat.id _,fun _ => rfl,fun _ => rfl⟩

lemma trunc (i : natDirPoset.{v}.Idx) :
    IsBounded Vect2Cat (sys.{v}.obj i) (-(i.down : Int)) ((i.down : Int)) := by
  intro n hn
  change Vect2Cat.id (finVec2 (dim i n)) = Vect2Cat.zero (finVec2 (dim i n)) (finVec2 (dim i n))
  rw [show dim i n = 0 by unfold dim; split <;> omega]
  apply linext
  intro x
  exact congrArg ULift.up (funext fun k : Fin 0 => Fin.elim0 k)

lemma col (n : Int) : IsF2Colim (cone.{v}.deg n) := by
  constructor
  · intro y
    refine ⟨ULift.up n.natAbs, ?_⟩
    change ∃ x, (inc.{v} (dim (ULift.up n.natAbs) n) 1).toFun x = y
    have e : dim (ULift.up n.natAbs : natDirPoset.{v}.Idx) n = 1 := by
      unfold dim
      dsimp
      split <;> omega
    rw [e, same]
    exact ⟨y,rfl⟩
  · intro i x y h
    let j : natDirPoset.{v}.Idx := ULift.up (i.down + n.natAbs)
    have p : natDirPoset.le i j := Nat.le_add_right _ _
    refine ⟨j,p,?_⟩
    change (inc (dim i n) (dim j n)).toFun x = (inc (dim i n) (dim j n)).toFun y
    have e : dim j n = 1 := by
      unfold dim j
      dsimp
      split <;> omega
    rw [e]
    exact h

lemma nonzero : Vect2Cat.id (finVec2.{v} 1) ≠ Vect2Cat.zero (finVec2 1) (finVec2 1) := by
  intro h
  have e := ev h (ULift.up (fun _ => true))
  exact Bool.noConfusion (congrArg (fun x : ULift.{v} (Fin 1 → Bool) => x.down 0) e)

def forget : KHom Vect2Cat cone.{v}.pt cone.pt → ChainMap Vect2Cat cone.pt cone.pt :=
  Quot.lift id (by
    intro f g h
    obtain ⟨w,hw⟩ := h
    apply extCh
    intro m
    obtain ⟨n,rfl⟩ : ∃ n : Int, m = n+1 := ⟨m-1,by omega⟩
    specialize hw n
    change Vect2Cat.add (f.map _) (g.map _) =
      Vect2Cat.add (Vect2Cat.zero _ _) (Vect2Cat.comp (w (n+1)) (Vect2Cat.zero _ _)) at hw
    rw [cz, Vect2Cat.zero_add] at hw
    have e := congrArg (Vect2Cat.add (g.map (n+1))) hw
    rw [← Vect2Cat.add_assoc, Vect2Cat.add_comm (g.map _) (f.map _),
      Vect2Cat.add_assoc, show Vect2Cat.add (g.map (n+1)) (g.map (n+1)) = Vect2Cat.zero _ _
        from Vect2Cat.add_left_neg _, Vect2Cat.add_comm, Vect2Cat.zero_add,
      Vect2Cat.add_comm, Vect2Cat.zero_add] at e
    exact e)

lemma fail : ¬ ∃ α : ColimKHom Vect2Cat cone.{v}.pt sys,
    colimKComp Vect2Cat cone.pt cone α = kHomMk Vect2Cat (chainMapId Vect2Cat cone.pt) := by
  rintro ⟨α,h⟩
  revert h
  refine Quot.inductionOn α ?_
  rintro ⟨i,f⟩ e
  have eq := congrArg forget e
  change chainMapComp Vect2Cat (cone.ι i) f = chainMapId Vect2Cat cone.pt at eq
  let n : Int := i.down + (1 : Int)
  have he := congrArg (fun t => ChainMap.map t n) eq
  change Vect2Cat.comp (inc (dim i n) 1) (f.map n) = Vect2Cat.id (finVec2 1) at he
  apply nonzero.{v}
  rw [← he]
  have z : inc.{v} (dim i n) 1 = Vect2Cat.zero _ _ := by
    unfold inc
    rw [dif_neg (show dim i n ≠ 1 by unfold dim n; split <;> omega)]
  rw [z]
  rfl

section
variable {I : DirPoset.{v}} {F : ChainDirSys Vect2Cat.{v} I}
  {c : ChainCocone Vect2Cat F} (hc : ∀ n, IsF2Colim (c.deg n))

lemma diff {X Y : ChainCx Vect2Cat.{v}} (f : ChainMap Vect2Cat X Y) (n : Int)
    (x : (X.obj n).Carrier) :
    (Y.d n).toFun ((f.map n).toFun x) = (f.map (n+1)).toFun ((X.d n).toFun x) :=
  ev (f.comm n) x

lemma leg {i j : I.Idx} (h : I.le i j) (n : Int) (x : ((F.obj i).obj n).Carrier) :
    ((c.ι j).map n).toFun (((F.map h).map n).toFun x) = ((c.ι i).map n).toFun x :=
  ev (c.comm h n) x

include hc in
lemma cycle (n : Int) (z : (c.pt.obj n).Carrier)
    (hz : (c.pt.d n).toFun z = (c.pt.obj (n+1)).zero) :
    ∃ i, ∃ x : ((F.obj i).obj n).Carrier,
      ((F.obj i).d n).toFun x = ((F.obj i).obj (n+1)).zero ∧
      ((c.ι i).map n).toFun x = z := by
  obtain ⟨i,x,hx⟩ := (hc n).1 z
  dsimp only [ChainCocone.deg, ChainDirSys.deg] at x hx
  obtain ⟨j,h,e⟩ := (hc (n+1)).2 i (((F.obj i).d n).toFun x) ((F.obj i).obj (n+1)).zero
    (by
      dsimp only [ChainCocone.deg]
      rw [← diff, hx, hz, mz])
  refine ⟨j, ((F.map h).map n).toFun x, ?_, (leg h n x).trans hx⟩
  rw [diff]
  exact e.trans (mz _)

include hc in
lemma boundary (n : Int) (i : I.Idx) (x : ((F.obj i).obj (n+1)).Carrier)
    (y : (c.pt.obj n).Carrier) (e : (c.pt.d n).toFun y = ((c.ι i).map (n+1)).toFun x) :
    ∃ j, ∃ h : I.le i j, ∃ w : ((F.obj j).obj n).Carrier,
      ((F.obj j).d n).toFun w = ((F.map h).map (n+1)).toFun x := by
  obtain ⟨k,z,hz⟩ := (hc n).1 y
  dsimp only [ChainCocone.deg, ChainDirSys.deg] at z hz
  obtain ⟨l,p,q⟩ := I.directed i k
  let w := ((F.map q).map n).toFun z
  obtain ⟨j,h,he⟩ := (hc (n+1)).2 l (((F.obj l).d n).toFun w)
    (((F.map p).map (n+1)).toFun x) (by
      dsimp only [ChainCocone.deg]
      unfold w
      rw [← diff, leg, hz, e, leg])
  refine ⟨j,I.trans p h,((F.map h).map n).toFun w,?_⟩
  rw [diff, F.map_trans p h]
  exact he
end
end CompactProof
open CompactProof

theorem OMA.solution : type_of% @OMA.S_mo_312870.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro O D I X a b hb F c hc
    refine ⟨fun k => ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,kinj hb hc⟩⟩
    · intro f
      obtain ⟨i,g,hg⟩ := liftAll hb hc 0 id (fun n => (Int.add_zero n).symm) (· + k) f
      exact ⟨Quot.mk _ ⟨i,g⟩, funext hg⟩
    · intro α β
      refine Quot.inductionOn α ?_
      rintro ⟨i,f⟩
      refine Quot.inductionOn β ?_
      rintro ⟨j,g⟩ e
      exact Quot.sound (pair hb hc (· + k) i j f g (congrFun e))
    · intro f
      obtain ⟨i,g,hg⟩ := liftCh hb hc f
      exact ⟨Quot.mk _ ⟨i,g⟩,hg⟩
    · intro α β
      refine Quot.inductionOn α ?_
      rintro ⟨i,f⟩
      refine Quot.inductionOn β ?_
      rintro ⟨j,g⟩ e
      exact Quot.sound (pair hb hc id i j f.map g.map (fun n =>
        congrArg (fun t => ChainMap.map t n) e))
    · intro φ
      refine Quot.inductionOn φ ?_
      intro f
      obtain ⟨i,g,hg⟩ := liftCh hb hc f
      exact ⟨Quot.mk _ ⟨i,g⟩,congrArg (kHomMk D) hg⟩
  · intro V hv I F c hc
    exact compact hc V hv
  · refine ⟨sys,cone,fun _ => fd 1,fun i => ⟨trunc i,fun n => fd (dim i n)⟩,
      col,CompactProof.fail,?_⟩
    intro a b hb
    exact nonzero (hb (b+1) (Or.inr (by omega)))
  · intro I F c hc n
    exact ⟨cycle hc n, boundary hc n⟩
