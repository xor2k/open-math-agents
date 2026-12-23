import OMAStatements.S_mo_218028
import Mathlib

open OMA.S_mo_218028 List
namespace Tiles

instance (r : Rect) (x y : ℕ) : Decidable (r.contains x y) := by
  unfold Rect.contains
  infer_instance

def val (x y : ℕ) (r : Rect) := if r.contains x y then 1 else 0
def cnt (x y : ℕ) (l : List Rect) := (l.map (val x y)).sum

lemma zero (x y : ℕ) (l : List Rect) :
    cnt x y l = 0 ↔ ∀ i : Fin l.length, ¬ (l.get i).contains x y := by
  induction l with
  | nil => simp [cnt]
  | cons a l ih =>
    change val x y a + cnt x y l = 0 ↔ _
    simp only [length_cons, Fin.forall_fin_succ, get_cons_zero]
    simp [ih, val]

lemma one (x y : ℕ) (l : List Rect) :
    cnt x y l = 1 ↔ ∃ i : Fin l.length, (l.get i).contains x y ∧
      ∀ j : Fin l.length, (l.get j).contains x y → j = i := by
  induction l with
  | nil => simp [cnt]
  | cons a l ih =>
    change val x y a + cnt x y l = 1 ↔ _
    simp only [length_cons, Fin.exists_fin_succ]
    simp only [Fin.forall_fin_succ, List.get_cons_zero,
      Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _), Fin.succ_inj, implies_true, true_and,
      imp_false]
    by_cases h : a.contains x y <;> simp [h, val, zero, ih]

lemma inside {x y : ℕ} {l : List Rect} {a : Rect} (ha : a ∈ l)
    (h : a.contains x y) : 0 < cnt x y l := by
  obtain ⟨i,rfl⟩ := List.get_of_mem ha
  exact Nat.pos_of_ne_zero fun e => (zero _ _ _).mp e i h

lemma spec {R : Rect} {l : List Rect} :
    IsDissection R l ↔ ∀ x y, cnt x y l = val x y R := by
  constructor
  · intro h x y
    unfold val
    split
    · exact (one _ _ _).mpr (h.2 _ _ ‹_›)
    · exact (zero _ _ _).mpr fun i hi => by
        exact absurd (h.1 _ (get_mem _ i) _ _ hi) ‹_›
  · intro h
    constructor
    · intro a ha x y hc
      have := inside ha hc
      rw [h] at this
      by_contra hn
      simp [val, hn] at this
    · intro x y hc
      apply (one _ _ _).mp
      simp [h, val, hc]

lemma add (x y : ℕ) (l m : List Rect) :
    cnt x y (l ++ m) = cnt x y l + cnt x y m := by simp [cnt]

lemma perm {R : Rect} {l m : List Rect} (h : IsDissection R l) (p : l.Perm m) :
    IsDissection R m := spec.mpr fun x y =>
  (p.symm.map (val x y)).sum_eq.trans (spec.mp h x y)

lemma cut (l : List Rect) (i : ℕ) (hi : i < l.length) :
    l.take i ++ l.get ⟨i,hi⟩ :: l.drop (i+1) = l := by
  rw [List.get_eq_getElem, ← List.drop_eq_getElem_cons hi, take_append_drop]

lemma front (l t : List Rect) (i : ℕ) :
    (substAt l i t).Perm (t ++ (l.take i ++ l.drop (i+1))) := by
  unfold substAt
  rw [← append_assoc]
  exact perm_append_comm.append_right _

lemma expand {R S : Rect} {t u : List Rect} (h : IsDissection S t) :
    IsDissection R (t ++ u) ↔ IsDissection R (S :: u) := by
  rw [spec, spec]
  simp only [add, spec.mp h]
  rfl

lemma comp (R : Rect) (l t : List Rect) (i : ℕ) (hi : i < l.length)
    (h : IsDissection R l) (g : IsDissection (l.get ⟨i,hi⟩) t) :
    IsDissection R (substAt l i t) := by
  apply perm _ (front l t i).symm
  apply (expand g).mpr
  apply perm _ perm_middle
  rwa [cut]

lemma coarse (R : Rect) (l : List Rect) :
    IsDecomposable R l ↔ HasProperCoarsening R l := by
  constructor
  · rintro ⟨p,t,i,hi,hp,ht,h,g,q⟩
    refine ⟨_,t,p.take i ++ p.drop (i+1),ht,?_,(front p t i).symm.trans q,g,?_⟩
    · simp only [length_append, length_take, length_drop]
      omega
    · apply perm _ perm_middle
      rwa [cut]
  · rintro ⟨s,t,u,ht,hu,p,h,g⟩
    exact ⟨s::u,t,0,by simp,by simp; omega,ht,g,h,p⟩

lemma shift (l t u : List Rect) (j : ℕ) :
    substAt (l ++ t) (l.length + j) u = l ++ substAt t j u := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [length_cons, Nat.succ_add]
    simpa [substAt] using congrArg (List.cons a) ih

lemma seqn (l t u : List Rect) (i j : ℕ) (hi : i < l.length) (hj : j < t.length) :
    substAt (substAt l i t) (i+j) u = substAt l i (substAt t j u) := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => simp at hi
    | cons a l =>
      simp [substAt, take_append_of_le_length (Nat.le_of_lt hj),
        drop_append_of_le_length hj, append_assoc]
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons a l =>
      rw [Nat.succ_add]
      simpa [substAt] using congrArg (List.cons a) (ih l (by simpa using hi))

lemma parn (l t u : List Rect) (i j : ℕ) (hi : i < j) (hj : j < l.length) :
    substAt (substAt l i t) (j-1+t.length) u = substAt (substAt l j u) i t := by
  induction i generalizing l j with
  | zero =>
    cases l with
    | nil => simp at hj
    | cons a l =>
      cases j with
      | zero => omega
      | succ j => simpa [substAt, Nat.add_comm j t.length] using shift t l u j
  | succ i ih =>
    cases l with
    | nil => simp at hj
    | cons a l =>
      cases j with
      | zero => omega
      | succ j =>
        rw [show j.succ - 1 + t.length = (j-1+t.length).succ by omega]
        simpa [substAt] using congrArg (List.cons a) (ih l j (by omega) (by simpa using hj))

lemma strips (x y h : ℕ) (hh : 0 < h) (w : List ℕ) (hw : ∀ a ∈ w, 0 < a)
    (i j : ℕ) : cnt i j (horizStrips x y h hh w hw) =
    if x ≤ i ∧ i < x + natSum w ∧ y ≤ j ∧ j < y+h then 1 else 0 := by
  induction w generalizing x with
  | nil => simp [cnt, horizStrips, natSum]; omega
  | cons a l ih =>
    rw [horizStrips, natSum]
    change val i j _ + cnt i j _ = _
    rw [ih]
    simp only [val, mkStrip, Rect.contains]
    grind

def pick (p q i : ℕ) (c : ℤ) (w : W2Tree) :=
  if w.p = p ∧ w.q = q ∧ w.i = i then c else 0

def tot (l : List W2Tree) (f : W2Tree → ℤ) := (l.map f).sum

lemma row (p q i : ℕ) (c : ℤ) (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (k : ℕ) (hk : k ≤ a) :
    tot (enumW2ForPQ a b ha hb k hk) (pick p q i c) =
    if a=p ∧ b=q ∧ i<k then c else 0 := by
  induction k with
  | zero => simp [enumW2ForPQ,tot]
  | succ k ih =>
    rw [enumW2ForPQ]
    change pick p q i c _ + tot _ _ = _
    rw [ih]
    simp only [pick]
    grind

lemma rows (p q i : ℕ) (c : ℤ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hi : i < p)
    (n k : ℕ) :
    tot (enumW2Aux n k) (pick p q i c) =
    if p+q=n+1 ∧ p≤k+1 then c else 0 := by
  induction k with
  | zero => simp [enumW2Aux,tot, show ¬ p ≤ 1 by omega]
  | succ k ih =>
    rw [enumW2Aux]
    dsimp only
    split
    · rw [show ∀ l m f, tot (l ++ m) f = tot l f + tot m f by
            intros; simp [tot], row, ih]
      grind
    · rw [ih]
      grind

lemma eval (n p q i : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hi : i < p) (c : ℤ) :
    tot (allW2Trees n) (fun w => dMu n w * pick p q i c w) =
    if p+q=n+1 then stasheffSign p q i * c else 0 := by
  have e : (fun w => dMu n w * pick p q i c w) =
      pick p q i ((if p+q=n+1 then stasheffSign p q i else 0) * c) := by
    funext w
    unfold pick dMu
    split_ifs <;> grind
  rw [e, allW2Trees, rows _ _ _ _ hp hq hi]
  grind

lemma linear (l : List W2Tree) (f g h : W2Tree → ℤ) :
    intSum (l.map fun w => f w * (g w + h w)) =
    tot l (fun w => f w * g w) + tot l (fun w => f w * h w) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [map_cons,intSum,ih,tot,sum_cons]
    ring

lemma sign (n : ℕ) : (if n % 2 = 0 then (1:ℤ) else -1) = (-1)^n := by
  rw [← Nat.mod_add_div n 2]
  simp [pow_add, pow_mul]
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> simp [h]

lemma sq (n : ℕ) (u : W3Tree) : dSquaredCoeff n u = 0 := by
  unfold dSquaredCoeff
  cases u with
  | seq r s t a b hr hs ht ha hb =>
    change intSum ((allW2Trees n).map fun w => dMu n w *
      (pick (r+s-1) t (a+b) (stasheffSign r s a) w +
       pick r (s+t-1) a ((if (r-2)%2=0 then 1 else -1) * stasheffSign s t b) w)) = 0
    rw [linear, eval _ _ _ _ (by omega) ht (by omega), eval _ _ _ _ hr (by omega) ha,
      show r+s-1+t = r+(s+t-1) by omega]
    split
    · simp only [stasheffSign, sign, ← pow_add]
      obtain ⟨S,hS⟩ := Nat.exists_eq_add_of_le hs
      obtain ⟨T,hT⟩ := Nat.exists_eq_add_of_le ht
      obtain ⟨R,hR⟩ := Nat.exists_eq_add_of_le hr
      rw [show r+s-1 = r+S+1 by omega, show t-1 = T+1 by omega,
        show s-1 = S+1 by omega, show s+t-1-1 = S+T+2 by omega,
        show r-2 = R by omega, hR, hS]
      ring
    · rfl
  | par r s t a b hr hs ht ha hb =>
    change intSum ((allW2Trees n).map fun w => dMu n w *
      (pick (r+s-1) t (b+s-1) (stasheffSign r s a) w +
       pick (r+t-1) s a ((if ((s-2)*(t-2))%2=0 then 1 else -1) * stasheffSign r t b) w)) = 0
    rw [linear, eval _ _ _ _ (by omega) ht (by omega), eval _ _ _ _ (by omega) hs (by omega),
      show r+s-1+t = r+t-1+s by omega]
    split
    · simp only [stasheffSign, sign, ← pow_add]
      obtain ⟨S,hS⟩ := Nat.exists_eq_add_of_le hs
      obtain ⟨T,hT⟩ := Nat.exists_eq_add_of_le ht
      obtain ⟨R,hR⟩ := Nat.exists_eq_add_of_le hr
      rw [show r+s-1 = r+S+1 by omega, show t-1 = T+1 by omega,
        show s-1 = S+1 by omega, show b+s-1 = b+S+1 by omega,
        show r+t-1 = r+T+1 by omega, show s-2 = S by omega, show t-2 = T by omega]
      ring_nf
      rw [mul_comm S 2, pow_mul]
      norm_num
    · rfl

lemma origin (r : Rect) : r.contains r.x0 r.y0 := ⟨le_rfl,r.hx,le_rfl,r.hy⟩

lemma pin : IsDissection square3x3 pinwheel5 := by
  apply spec.mpr
  intro x y
  by_cases h : x < 3 ∧ y < 3
  · obtain ⟨hx,hy⟩ := h
    interval_cases x <;> interval_cases y <;> rfl
  · simp [cnt,pinwheel5,val,square3x3,Rect.contains]
    grind

lemma apart {s : Rect} {u : List Rect} (g : IsDissection square3x3 (s::u))
    {a : Rect} (ha : a ∈ u) (x y : ℕ) (h : a.contains x y) : ¬ s.contains x y := by
  intro hs
  have e := spec.mp g x y
  change val x y s + cnt x y u = _ at e
  have := inside ha h
  simp [val,hs] at e
  grind

set_option maxHeartbeats 2000000 in
lemma rigid (s a b : Rect) (ha : a ∈ pinwheel5) (hb : b ∈ pinwheel5)
    (ne : a ≠ b) (h : s.contains a.x0 a.y0) (k : s.contains b.x0 b.y0)
    (p : s.contains 0 0 ↔ s.contains 1 0)
    (q : s.contains 2 0 ↔ s.contains 2 1)
    (r : s.contains 1 2 ↔ s.contains 2 2)
    (t : s.contains 0 1 ↔ s.contains 0 2)
    (x y : ℕ) (hx : x < 3) (hy : y < 3) : s.contains x y := by
  simp [pinwheel5] at ha hb
  simp only [Rect.contains] at *
  grind (splits := 40)

lemma indec : ¬ IsDecomposable square3x3 pinwheel5 := by
  intro d
  obtain ⟨s,l,u,hl,hu,p,f,g⟩ := (coarse _ _).mp d
  have same (a : Rect) (ha : a ∈ pinwheel5) (x y i j : ℕ)
      (h : a.contains x y) (k : a.contains i j) :
      s.contains x y ↔ s.contains i j := by
    rcases mem_append.mp (p.mem_iff.mpr ha) with m|m
    · exact iff_of_true (f.1 _ m _ _ h) (f.1 _ m _ _ k)
    · exact iff_of_false (apart g m _ _ h) (apart g m _ _ k)
  have e := same _ (show pinwheel5[0] ∈ pinwheel5 from getElem_mem _) 0 0 1 0 (by decide) (by decide)
  have e' := same _ (show pinwheel5[1] ∈ pinwheel5 from getElem_mem _) 2 0 2 1 (by decide) (by decide)
  have e'' := same _ (show pinwheel5[2] ∈ pinwheel5 from getElem_mem _) 1 2 2 2 (by decide) (by decide)
  have e''' := same _ (show pinwheel5[3] ∈ pinwheel5 from getElem_mem _) 0 1 0 2 (by decide) (by decide)
  match l,u with
  | a::b::l,c::u =>
    have ma : a ∈ a::b::l := by simp
    have mb : b ∈ a::b::l := by simp
    have mc : c ∈ c::u := by simp
    have ne : a ≠ b := by
      intro eq
      subst b
      have z := spec.mp f a.x0 a.y0
      change val _ _ a + (val _ _ a + cnt _ _ l) = _ at z
      simp [val,origin] at z
      grind
    have hc := g.1 c (by simp) _ _ (origin c)
    exact apart g mc _ _ (origin c) (rigid s a b
      (p.mem_iff.mp (mem_append_left _ ma)) (p.mem_iff.mp (mem_append_left _ mb))
      ne (f.1 _ ma _ _ (origin a)) (f.1 _ mb _ _ (origin b)) e e' e'' e'''
      _ _ hc.2.1 hc.2.2.2)
  | [],_ => simp at hl
  | [_],_ => simp at hl
  | _,[] => simp at hu

variable {G : Rect → List Rect → Type}
def Good (l m : List Rect) :=
  l.length ≤ m.length ∧ (∀ x y, cnt x y m = cnt x y l) ∧
  (m = l ∨ ∃ s t u, 2 ≤ List.length t ∧ l.length ≤ List.length u + 1 ∧
    IsDissection s t ∧ (t ++ u).Perm m)

lemma forest (ok : ∀ c cs, G c cs → IsDissection c cs)
    {l : List Rect} (ts : OpTreeList G l) : Good l ts.leaves := by
  induction ts using OpTreeList.rec
    (motive_1 := fun c t => IsDissection c t.leaves ∧
      (t.leaves = [c] ∨ 2 ≤ t.leaves.length)) with
  | leaf c =>
    simp only [OpTree.leaves]
    exact ⟨spec.mpr (by simp [cnt]), Or.inl trivial⟩
  | node g h ch ih =>
    rw [OpTree.leaves]
    exact ⟨spec.mpr fun x y => (ih.2.1 x y).trans (spec.mp (ok _ _ g) x y),
      Or.inr (h.trans ih.1)⟩
  | nil =>
    rw [OpTreeList.leaves]
    exact ⟨le_rfl,fun _ _ => rfl,Or.inl rfl⟩
  | @cons c cs t ts ht hs =>
    rw [OpTreeList.leaves]
    obtain ⟨len,eq,alt⟩ := hs
    refine ⟨?_,?_,?_⟩
    · rw [length_append,length_cons]
      rcases ht.2 with e|e
      · rw [e,length_singleton]; omega
      · omega
    · intro x y
      rw [add,spec.mp ht.1,eq]
      rfl
    · rcases ht.2 with e|e
      · rw [e,singleton_append]
        rcases alt with a|⟨s,v,u,hv,hu,f,p⟩
        · exact Or.inl (by rw [a])
        · exact Or.inr ⟨s,v,c::u,hv,by simp; omega,f,perm_middle.trans (p.cons _)⟩
      · exact Or.inr ⟨c,_,ts.leaves,e,by simpa using len,ht.1,Perm.refl _⟩

lemma generator (ok : ∀ c cs, G c cs → IsDissection c cs)
    (t : OpTree G square3x3) (p : t.leaves.Perm pinwheel5) :
    ∃ cs : List Rect, cs.length = 5 ∧ cs.Perm pinwheel5 ∧ Nonempty (G square3x3 cs) := by
  cases t with
  | leaf => simpa [OpTree.leaves,pinwheel5] using p.length_eq
  | @node _ cs g h ts =>
    rw [OpTree.leaves] at p
    rcases (forest ok ts).2.2 with e|⟨s,v,u,hv,hu,f,q⟩
    · rw [e] at p
      exact ⟨_,p.length_eq,p,⟨g⟩⟩
    · exfalso
      apply indec
      apply (coarse _ _).mpr
      exact ⟨s,v,u,hv,by omega,q.trans p,f,(expand f).mp (perm pin (q.trans p).symm)⟩

def mass (a : Rect) := val 0 0 a + val 1 1 a + val 0 1 a + val 1 0 a

lemma binary {r a b : Rect} (d : IsDissection r [a,b]) (x y : ℕ) :
    val x y a + val x y b = val x y r := by
  simpa [cnt] using spec.mp d x y

lemma total {r a b : Rect} (d : IsDissection r [a,b]) : mass a + mass b = mass r := by
  unfold mass
  rw [← binary d, ← binary d 1 1, ← binary d 0 1, ← binary d 1 0]
  omega

lemma flip {r a b : Rect} (d : IsDissection r [a,b]) : IsDissection r [b,a] :=
  perm d (Perm.swap _ _ _)

lemma bound {a b : Rect} (d : IsDissection square2x2 [a,b]) : mass a ≤ 2 := by
  have h := d.1 b (by simp) _ _ (origin b)
  have k := binary d b.x0 b.y0
  rw [show val _ _ b = 1 from if_pos (origin b), show val _ _ square2x2 = 1 from if_pos h] at k
  simp only [mass,val,Rect.contains,square2x2] at h k ⊢
  grind

lemma half {a b : Rect} (d : IsDissection square2x2 [a,b]) : mass a = 2 := by
  have e := total d
  rw [show mass square2x2 = 4 by rfl] at e
  have := bound d
  have := bound (flip d)
  omega

lemma impossible {a b c u v : Rect} (d : IsDissection square2x2 [a,c])
    (e : IsDissection a [u,b]) (f : IsDissection square2x2 [u,v]) : False := by
  have h := d.1 a (by simp) _ _ (e.1 b (by simp) _ _ (origin b))
  have k := total e
  rw [half d, half f] at k
  have z : mass b = 0 := by omega
  have o := origin b
  simp only [mass,val,Rect.contains,square2x2] at h z o
  grind

def dir : {c : Rect} → BinTree c → Prop
  | _, .leaf _ => False
  | _, @BinTree.bin _ a b _ _ _ =>
      (a.contains 0 0 ∧ a.contains 0 1) ∨ (b.contains 0 0 ∧ b.contains 0 1)

lemma stable {c : Rect} {t u : BinTree c} (h : QuadStep t u)
    (hc : c = square2x2) : dir t ↔ dir u := by
  cases h with
  | swap => simp only [dir, or_comm]
  | @assocL _ _ _ _ _ _ d e f g =>
    subst_vars
    exact (impossible d e f).elim
  | @assocR _ _ _ _ _ _ d e f g =>
    subst_vars
    exact (impossible (flip d) (flip e) (flip f)).elim
  | congrL => rfl
  | congrR => rfl

lemma invariant {t u : BinTree square2x2} (h : QuadEquiv t u) : dir t ↔ dir u := by
  induction h with
  | refl => rfl
  | step h _ ih => exact (stable h rfl).trans ih

lemma grid : ∃ t u : BinTree square2x2,
    t.leaves.Perm grid4 ∧ u.leaves.Perm grid4 ∧ ¬ QuadEquiv t u := by
  let a := grid4[0]
  let b := grid4[1]
  let c := grid4[2]
  let d := grid4[3]
  let l : Rect := ⟨0,1,0,2,by decide,by decide⟩
  let r : Rect := ⟨1,2,0,2,by decide,by decide⟩
  let s : Rect := ⟨0,2,0,1,by decide,by decide⟩
  let t : Rect := ⟨0,2,1,2,by decide,by decide⟩
  have cuts : IsDissection square2x2 [l,r] ∧ IsDissection square2x2 [s,t] ∧
      IsDissection l [a,b] ∧ IsDissection r [c,d] ∧
      IsDissection s [a,c] ∧ IsDissection t [b,d] := by
    simp [spec,cnt,val,Rect.contains,a,b,c,d,grid4,square2x2,l,r,s,t]
    grind
  obtain ⟨hl,hs,hab,hcd,hac,hbd⟩ := cuts
  refine ⟨.bin hl (.bin hab (.leaf a) (.leaf b)) (.bin hcd (.leaf c) (.leaf d)),
    .bin hs (.bin hac (.leaf a) (.leaf c)) (.bin hbd (.leaf b) (.leaf d)),?_,?_,?_⟩
  · exact Perm.refl grid4
  · exact (Perm.swap b c [d]).cons a
  · intro h
    have e := invariant h
    simp [dir,l,r,s,t,Rect.contains] at e

end Tiles
open Tiles

theorem OMA.solution : type_of% @OMA.S_mo_218028.main := by
  refine ⟨fun R => spec.mpr (by simp [cnt]), Tiles.comp, seqn, parn,
    fun _ _ _ h p => Tiles.perm h p, fun R l _ => coarse R l, ?_,
    fun n u _ => Tiles.sq n u, ⟨rfl,rfl⟩, pin, indec, ?_, grid⟩
  · intro x y h hh w hw hn
    exact spec.mpr (strips x y h hh w hw)
  · intro G ok cover
    obtain ⟨t,p⟩ := cover _ _ pin
    exact generator ok t p
