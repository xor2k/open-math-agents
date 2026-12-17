import OMAStatements.S_mo_262820
import Mathlib

open OMA.S_mo_262820
namespace Bar
variable {G Q M A B : Type} {m : G → G → G} {u : Q → Q → Q}
  {z : M} {a : M → M → M} {v : M → M} {R : G → Q}

abbrev groupOf (h : IsAbGroup M z a v) : AddCommGroup M :=
  letI : Zero M := ⟨z⟩
  letI : Add M := ⟨a⟩
  letI : Neg M := ⟨v⟩
  {
  add := a
  zero := z
  neg := v
  add_assoc := h.1
  add_comm := h.2.1
  zero_add := h.2.2.1
  add_zero x := (h.2.1 _ _).trans (h.2.2.1 x)
  neg_add_cancel := h.2.2.2
  nsmul := nsmulRec
  zsmul := zsmulRec }

theorem natural (h : IsGroupHom m u R) (n) (f : Cochain Q M n) (g) :
    coboundary m z a v n (infMap R n f) g =
    infMap R _ (coboundary u z a v n f) g := by
  unfold infMap coboundary
  apply congrArg (finSum z a)
  funext i
  apply congrArg (altSign v i.val)
  apply congrArg f
  funext j
  unfold barFace
  split_ifs <;> first | rfl | apply h

theorem pullZ (h : IsGroupHom m u R) {n} {f : Cochain Q M n}
    (hf : IsCocycle u z a v n f) : IsCocycle m z a v n (infMap R n f) :=
  fun g => (natural h n f g).trans (hf _)

theorem pullB (h : IsGroupHom m u R) {n} {f : Cochain Q M n}
    (hf : IsCoboundary u z a v n f) : IsCoboundary m z a v n (infMap R n f) := by
  cases n with
  | zero => exact fun g => hf _
  | succ n =>
    obtain ⟨c,hc⟩ := hf
    exact ⟨infMap R n c, fun g => (natural h n c g).trans (hc _)⟩

set_option maxHeartbeats 2000000 in
theorem faces (hm : ∀ x y w, m (m x y) w = m x (m y w))
    {n} (i j : Fin (n+2)) (h : i ≤ j) (g : Fin (n+2) → G) :
    barFace m n j (barFace m (n+1) i.castSucc g) =
    barFace m n i (barFace m (n+1) j.succ g) := by
  funext k
  simp only [barFace, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | rfl | contradiction | exact hm _ _ _ | exact (hm _ _ _).symm | omega

section
variable [AddCommGroup M]

theorem fs {n} (f : Fin n → M) : finSum 0 (· + ·) f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_succ]; rfl

theorem signs (i j : Nat) (x : M) :
    altSign Neg.neg i (altSign Neg.neg j x) = altSign Neg.neg (i+j) x := by
  simp only [altSign, beq_iff_eq]
  split_ifs <;> first | rfl | apply neg_neg | omega

theorem nextSign (i : Nat) (x : M) :
    altSign Neg.neg (i+1) x = -altSign Neg.neg i x := by
  simp only [altSign, beq_iff_eq]
  split_ifs <;> first | rfl | symm; apply neg_neg | omega

theorem ssum {n} (i : Nat) (f : Fin n → M) :
    altSign Neg.neg i (∑ j, f j) = ∑ j, altSign Neg.neg i (f j) := by
  unfold altSign
  split <;> simp [*]

theorem cancelSum {n} (F : Fin (n+1) → Fin n → M)
    (h : ∀ i j : Fin n, i ≤ j → F i.castSucc j = -F j.succ i) :
    ∑ i, ∑ j, F i j = 0 := by
  have splitF (i : Fin (n+1)) (j : Fin n) :
      F i j = (if i.val ≤ j.val then F i j else 0) +
        (if i.val ≤ j.val then 0 else F i j) := by split <;> simp
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [splitF]
  simp only [Finset.sum_add_distrib]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := fun i : Fin (n+1) =>
    ∑ j : Fin n, if i.val ≤ j.val then 0 else F i j)]
  simp only [Fin.val_last, Fin.val_zero, Nat.zero_le, if_true, Finset.sum_const_zero,
    zero_add, Fin.val_succ, Fin.val_castSucc]
  have hz : (∑ j : Fin n, if n ≤ j.val then F (Fin.last n) j else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => if_neg (by omega)
  rw [hz, add_zero, ← neg_eq_iff_add_eq_zero, Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> first | omega | exact neg_zero | rw [h i j (by omega), neg_neg]

theorem square (hm : ∀ x y w, m (m x y) w = m x (m y w))
    (n) (f : Cochain G M n) (g) :
    coboundary m 0 (· + ·) Neg.neg (n+1) (coboundary m 0 (· + ·) Neg.neg n f) g = 0 := by
  simp only [coboundary, fs, ssum, signs]
  apply cancelSum
  intro i j h
  simp only [Fin.val_castSucc, Fin.val_succ, faces hm i j h, Nat.succ_add, nextSign,
    neg_neg, Nat.add_comm i.val j.val]

theorem join {p q : Nat} (F : Fin (p+q+2) → M) (L : Fin (p+2) → M) (T : Fin (q+2) → M)
    (hl : ∀ i : Fin (p+1), F ⟨i.val, by omega⟩ = L i.castSucc)
    (ht : ∀ j : Fin (q+1), F ⟨p+1+j.val, by omega⟩ = T j.succ)
    (hc : L (Fin.last _) = -T 0) :
    ∑ i, F i = (∑ i, L i) + ∑ j, T j := by
  have aux {a b n : Nat} (h : n = a+b) (f : Fin n → M) :
      ∑ i, f i = (∑ i : Fin a, f ⟨i.val, by omega⟩) +
        ∑ j : Fin b, f ⟨a+j.val, by omega⟩ := by
    subst n
    exact Fin.sum_univ_add f
  rw [aux (a := p+1) (b := q+1) (by omega) F, Fin.sum_univ_castSucc L, Fin.sum_univ_succ T]
  simp_rw [hl, ht, hc]
  abel

variable [AddCommGroup B]
theorem mapD (l : B → M) (hl : ∀ x y, l (x+y) = l x + l y)
    (n) (f : Cochain G B n) (g) :
    l (coboundary m 0 (· + ·) Neg.neg n f g) =
    coboundary m 0 (· + ·) Neg.neg n (fun t => l (f t)) g := by
  let d := AddMonoidHom.mk' l hl
  change d _ = _
  simp only [coboundary, fs, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold altSign
  split
  · rfl
  · exact map_neg d _

set_option maxHeartbeats 1500000 in
theorem raw (m : G → G → G) (l : A → B → M)
    (hl : ∀ x y w, l x (y+w) = l x y + l x w)
    (p q) (f : Cochain G A p) (b : Cochain G B q) (g : Fin (p+q+1) → G) :
    coboundary m 0 (· + ·) Neg.neg (p+q) (cupProd l p q f b) g =
    coboundary m 0 (· + ·) Neg.neg p
      (fun t => l (f t) (b (fun j => g ⟨p+1+j.val, by omega⟩)))
      (fun i => g ⟨i.val, by omega⟩) +
    altSign Neg.neg p (l (f (takeTuple p (q+1) g))
      (coboundary m 0 (· + ·) Neg.neg q b (dropTuple p (q+1) g))) := by
  rw [mapD _ (hl _)]
  simp only [coboundary, fs, ssum, signs, cupProd]
  apply join
  · intro i
    apply congrArg (altSign Neg.neg i.val)
    congr 2
    funext k
    simp only [dropTuple, barFace]
    split_ifs <;> first | rfl | contradiction | omega | congr 2 <;> omega
  · intro j
    simp only [Fin.val_succ, show p+1+j.val = p+(j.val+1) by omega]
    apply congrArg (altSign Neg.neg _)
    congr 2 <;> funext k <;> simp only [takeTuple, dropTuple, barFace, Fin.val_succ]
      <;> split_ifs <;> first | rfl | contradiction | omega 
  · simp only [Fin.val_last, Fin.val_zero, Nat.add_zero, nextSign]
    apply congrArg Neg.neg
    apply congrArg (altSign Neg.neg p)
    congr 2 <;> funext k <;> simp only [takeTuple, dropTuple, barFace, Fin.val_last, Fin.val_zero]
      <;> split_ifs <;> first | rfl | contradiction | omega | congr 2 <;> omega

variable [AddCommGroup A] {l : A → B → M}
theorem leib (hl : IsBilinearPairing (· + ·) (· + ·) (· + ·) l)
    (m : G → G → G) (p q) (f : Cochain G A p) (b : Cochain G B q)
    (g : Fin (p+q+1) → G) :
    coboundary m 0 (· + ·) Neg.neg (p+q) (cupProd l p q f b) g =
    cupProd l (p+1) q (coboundary m 0 (· + ·) Neg.neg p f) b
      (fun i => g ⟨i.val, by omega⟩) +
    altSign Neg.neg p (cupProd l p (q+1) f (coboundary m 0 (· + ·) Neg.neg q b) g) := by
  rw [raw m l hl.2]
  exact congrArg (· + _) (mapD (m := m)
    (fun x => l x (b (fun j => g ⟨p+1+j.val, by omega⟩)))
    (fun x y => hl.1 x y _) p f (fun i => g ⟨i.val, by omega⟩)).symm

theorem liftCup (hr : IsGroupHom m u R)
    (hl : IsBilinearPairing (· + ·) (· + ·) (· + ·) l)
    {d} {f : Cochain Q A (d+1)} {b : Cochain Q B 1}
    (hf : IsCocycle u 0 (· + ·) Neg.neg (d+1) f)
    (hb : IsCocycle u 0 (· + ·) Neg.neg 1 b)
    (hc : IsCoboundary m 0 (· + ·) Neg.neg (d+1) (infMap R _ f)) :
    IsCocycle u 0 (· + ·) Neg.neg (d+1+1) (cupProd l _ _ f b) ∧
    IsCoboundary m 0 (· + ·) Neg.neg (d+1+1) (infMap R _ (cupProd l _ _ f b)) := by
  have zl (y : B) : l 0 y = 0 := map_zero (AddMonoidHom.mk' (fun x => l x y) (fun x w => hl.1 x w y))
  have zr (x : A) : l x 0 = 0 := map_zero (AddMonoidHom.mk' (l x) (hl.2 x))
  constructor
  · intro g
    rw [leib hl]
    simp [cupProd, hf _, hb _, zl, zr, altSign]
  · obtain ⟨c, hc⟩ := hc
    refine ⟨cupProd l d 1 c (infMap R _ b), ?_⟩
    intro g
    rw [leib hl]
    simp only [cupProd, hc, pullZ hr hb _, zr, altSign, neg_zero, ite_self, add_zero]
    rfl
end

section
variable [AddCommGroup B] [AddCommGroup M] {o : Q} {iv : Q → Q}
  {e : Cochain Q B 2}

def two (x y : Q) : Fin 2 → Q := fun i => if i.val == 0 then x else y

theorem two_eta (t : Fin 2 → Q) : t = two (t 0) (t 1) := by
  funext i
  fin_cases i <;> rfl

theorem extB (u : Q → Q → Q) (e : Cochain Q B 2) :
    IsCoboundary (extMul u (· + ·) e) 0 (· + ·) Neg.neg 2 (infMap Prod.snd _ e) := by
  refine ⟨fun g => -(g 0).1, ?_⟩
  intro g
  unfold infMap
  rw [two_eta (fun i => (g i).2)]
  change -(g 1).1 + (-(-((g 0).1 + (g 1).1 + e (two (g 0).2 (g 1).2))) +
    (-(g 0).1 + 0)) = e (two (g 0).2 (g 1).2)
  abel

omit [AddCommGroup B] in
theorem delta2 (u : Q → Q → Q) (z : B) (a : B → B → B) (v : B → B)
    (e : Cochain Q B 2) (g : Fin 3 → Q) :
    coboundary u z a v 2 e g =
      a (e (two (g 1) (g 2))) (a (v (e (two (u (g 0) (g 1)) (g 2))))
        (a (e (two (g 0) (u (g 1) (g 2)))) (a (v (e (two (g 0) (g 1)))) z))) := by
  have H (i : Fin 4) := two_eta (barFace u 2 i g)
  change a (e (barFace u 2 0 g)) (a (v (e (barFace u 2 1 g)))
    (a (e (barFace u 2 2 g)) (a (v (e (barFace u 2 3 g))) z))) = _
  rw [H 0, H 1, H 2, H 3]
  rfl

theorem extension (hq : IsGroup Q o u iv) (he : IsNorm2Cocycle o u 0 (· + ·) Neg.neg e) :
    IsGroup (B × Q) (0,o) (extMul u (· + ·) e) (extInv iv (· + ·) Neg.neg e) := by
  have E (x y w : Q) : e (two x y) + e (two (u x y) w) =
      e (two y w) + e (two x (u y w)) := by
    have H := he.1 ![x,y,w]
    rw [delta2] at H
    change e (two y w) + (-e (two (u x y) w) + (e (two x (u y w)) +
      (-e (two x y) + 0))) = 0 at H
    rw [← sub_eq_zero]
    trans -(e (two y w) + (-e (two (u x y) w) + (e (two x (u y w)) +
      (-e (two x y) + 0))))
    · abel
    · rw [H, neg_zero]
  have I (x : Q) : e (two (iv x) x) = e (two x (iv x)) := by
    have H := E x (iv x) x
    rw [hq.2.2.2.2, hq.2.2.2.1, show e (two o x) = 0 from he.2.1 x,
      show e (two x o) = 0 from he.2.2 x, add_zero, add_zero] at H
    exact H.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y w
    refine Prod.ext ?_ (hq.1 _ _ _)
    change x.1 + y.1 + e (two x.2 y.2) + w.1 + e (two (u x.2 y.2) w.2) =
      x.1 + (y.1 + w.1 + e (two y.2 w.2)) + e (two x.2 (u y.2 w.2))
    calc
      _ = x.1 + y.1 + w.1 + (e (two x.2 y.2) + e (two (u x.2 y.2) w.2)) := by abel
      _ = _ := by rw [E]; abel
  · intro x
    exact Prod.ext (by simp only [extMul, zero_add, add_zero, he.2.1]) (hq.2.1 _)
  · intro x
    exact Prod.ext (by simp only [extMul, add_zero, he.2.2]) (hq.2.2.1 _)
  · intro x
    refine Prod.ext ?_ (hq.2.2.2.1 _)
    change -x.1 + -e (two x.2 (iv x.2)) + x.1 + e (two (iv x.2) x.2) = 0
    rw [I]
    abel
  · intro x
    refine Prod.ext ?_ (hq.2.2.2.2 _)
    change x.1 + (-x.1 + -e (two x.2 (iv x.2))) + e (two x.2 (iv x.2)) = 0
    abel

theorem transgress (hr : IsGroupHom m u R)
    (he : IsCocycle u 0 (· + ·) Neg.neg 2 e)
    (hc : IsCoboundary m 0 (· + ·) Neg.neg 2 (infMap R _ e))
    (k) (f : Cochain Q (AbHom (HAdd.hAdd : B → B → B) (HAdd.hAdd : M → M → M)) k)
    (hf : ∀ g n, coboundary u 0 (· + ·) Neg.neg k (fun t => (f t).1 n) g = 0) :
    IsCocycle u 0 (· + ·) Neg.neg (k+2) (lhsD2 e k f) ∧
    IsCoboundary m 0 (· + ·) Neg.neg (k+2) (infMap R _ (lhsD2 e k f)) := by
  have addEval : ∀ x : AbHom (HAdd.hAdd : B → B → B) (HAdd.hAdd : M → M → M),
      ∀ y w, evalPairing x (y+w) = evalPairing x y + evalPairing x w := fun x => x.property
  constructor
  · intro g
    unfold lhsD2
    rw [raw _ _ addEval, he _]
    unfold evalPairing
    rw [hf]
    have zeroEval (t) : (f t).1 0 = 0 := map_zero (AddMonoidHom.mk' _ (f t).property)
    simp [zeroEval, altSign]
  · obtain ⟨c,hc⟩ := hc
    let d := cupProd evalPairing k 1 (infMap R k f) c
    refine ⟨fun t => altSign Neg.neg k (d t), ?_⟩
    intro g
    have ha (x y : M) : altSign Neg.neg k (x+y) = altSign Neg.neg k x + altSign Neg.neg k y := by
      unfold altSign
      split <;> simp [add_comm]
    have H (n : B) : IsCocycle m 0 (· + ·) Neg.neg k
        (fun t => (infMap R k f t).1 n) :=
      pullZ hr (f := fun t => (f t).1 n) (fun g => hf g n)
    rw [← mapD _ ha]
    unfold d
    rw [raw _ _ addEval, hc]
    unfold evalPairing
    rw [H _ _, zero_add]
    unfold altSign
    split
    · rfl
    · rw [neg_neg]; rfl
end

theorem boolAb : IsAbGroup Bool false z2Add id := by
  unfold IsAbGroup
  decide

theorem boolPair : IsBilinearPairing z2Add z2Add z2Add (fun x y => x && y) := by
  unfold IsBilinearPairing
  decide

theorem boolZ : IsCocycle z2Add false z2Add id 2 z2Cocycle2 := by
  intro g
  rw [delta2]
  change z2Add (g 1 && g 2) (z2Add (z2Add (g 0) (g 1) && g 2)
    (z2Add (g 0 && z2Add (g 1) (g 2)) (z2Add (g 0 && g 1) false))) = false
  cases g 0 <;> cases g 1 <;> cases g 2 <;> rfl

theorem boolOne : IsCocycle z2Add false z2Add id 1 z2Cocycle1 := by
  intro g
  change z2Add (g 1) (z2Add (z2Add (g 0) (g 1)) (z2Add (g 0) false)) = false
  cases g 0 <;> cases g 1 <;> rfl

theorem nonTwo : ¬ IsCoboundary z2Add false z2Add id 2 z2Cocycle2 := by
  rintro ⟨c,h⟩
  have H (x : Bool) := h (fun _ => x)
  have hc (t : Fin 1 → Bool) : c t = c (fun _ => t 0) := by
    exact congrArg c (by funext i; fin_cases i; rfl)
  have K (x : Bool) : z2Add (c (fun _ => x)) (z2Add (c (fun _ => z2Add x x))
      (z2Add (c (fun _ => x)) false)) = (x && x) := by
    specialize H x
    let t : Fin 2 → Bool := fun _ => x
    change z2Add (c (barFace z2Add 1 0 t)) (z2Add (c (barFace z2Add 1 1 t))
      (z2Add (c (barFace z2Add 1 2 t)) false)) = (x && x) at H
    rw [hc (barFace z2Add 1 0 t), hc (barFace z2Add 1 1 t), hc (barFace z2Add 1 2 t)] at H
    exact H
  have h0 := K false
  have h1 := K true
  change z2Add (c (fun _ => true)) (z2Add (c (fun _ => false))
    (z2Add (c (fun _ => true)) false)) = true at h1
  change z2Add (c (fun _ => false)) (z2Add (c (fun _ => false))
    (z2Add (c (fun _ => false)) false)) = false at h0
  cases hF : c (fun _ => false) <;> cases hT : c (fun _ => true) <;>
    simp [hF, hT, z2Add] at h0 h1

theorem nonThree : ¬ IsCoboundary z2Add false z2Add id 3
    (cupProd (fun x y => x && y) 2 1 z2Cocycle2 z2Cocycle1) := by
  rintro ⟨c,h⟩
  have h0 := h ![true,false,true]
  have h1 := h ![true,true,true]
  rw [delta2] at h0 h1
  let x := c (two false true)
  let y := c (two true false)
  let w := c (two true true)
  change z2Add x (z2Add w (z2Add w (z2Add y false))) = false at h0
  change z2Add w (z2Add x (z2Add y (z2Add w false))) = true at h1
  exact (by decide : ∀ X Y W, z2Add X (z2Add W (z2Add W (z2Add Y false))) = false →
    z2Add W (z2Add X (z2Add Y (z2Add W false))) = true → False) x y w h0 h1

end Bar
open Bar

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_262820.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G o m i M z a v h b
    letI := groupOf b
    exact square h.1
  · intro G Q m u R M z a v h
    exact ⟨natural h, fun _ _ => pullZ h, fun _ _ => pullB h⟩
  · intros; rfl
  · intro G o m i A B M za aa va zb ab vb z a v l _ ha hb hm hl
    letI := groupOf ha
    letI := groupOf hb
    letI := groupOf hm
    exact leib (l := l) hl m
  · intro G Q o m i t u j R A B M za aa va zb ab vb z a v l _ _ hr ha hb hm hl d f b
    letI := groupOf ha
    letI := groupOf hb
    letI := groupOf hm
    exact liftCup hr (l := l) (f := f) (b := b) hl
  · intro G Q H P o m i t u j s n k w r y R S A B M za aa va zb ab vb z a v l
      _ _ _ _ hr hs ha hb hm hl d f b hf hβ hc
    letI := groupOf ha
    letI := groupOf hb
    letI := groupOf hm
    have hp : IsGroupHom (prodMul m n) (prodMul u r) (prodHom R S) :=
      fun x y => Prod.ext (hr _ _) (hs _ _)
    exact liftCup hp (l := l) hl
      (pullZ (m := prodMul u r) (R := Prod.fst) (fun _ _ => rfl) hf)
      (pullZ (m := prodMul u r) (R := Prod.snd) (fun _ _ => rfl) hβ)
      (pullB (m := prodMul m n) (R := Prod.fst) (fun _ _ => rfl) hc)
  · intro Q N M o u i zb ab vb z a v e hq hb hm he
    letI := groupOf hb
    letI := groupOf hm
    have hr : IsGroupHom (extMul u ab e) u Prod.snd := fun _ _ => rfl
    exact ⟨extension hq he, hr, extB u e, transgress (M := M) hr he.1 (extB u e)⟩
  · letI := groupOf boolAb
    let m := extMul z2Add z2Add z2Cocycle2
    have hr : IsGroupHom m z2Add Prod.snd := fun _ _ => rfl
    have hc := extB z2Add z2Cocycle2
    have H := liftCup hr (l := fun x y : Bool => x && y) boolPair boolZ boolOne hc
    let p := prodMul z2Add z2Add
    have hp : IsGroupHom (prodMul m z2Add) p
        (prodHom (Prod.snd : Bool × Bool → Bool) id) := fun _ _ => rfl
    have K := liftCup hp (l := fun x y : Bool => x && y) boolPair
      (pullZ (m := p) (R := Prod.fst) (fun _ _ => rfl) boolZ)
      (pullZ (m := p) (R := Prod.snd) (fun _ _ => rfl) boolOne)
      (pullB (m := prodMul m z2Add) (R := Prod.fst) (fun _ _ => rfl) hc)
    refine ⟨boolZ, nonTwo, hc, H.1, nonThree, H.2, K.1, ?_, K.2⟩
    intro h
    exact nonThree (pullB (m := z2Add) (R := fun x => (x,x)) (fun _ _ => rfl) h)
