import OMAStatements.S_mo_321546

namespace OMA.S_mo_321546_proof

open OMA.S_mo_321546

private lemma fixed_later {G M : Type} {gG : Grp G} {mM : GMod gG M}
    {S : NormalDescSystem gG} {i j : Nat} {m : M}
    (h : i ≤ j) (hm : IsFixed mM S i m) : IsFixed mM S j m := by
  induction h with
  | refl => exact hm
  | step _ ih => exact fun g hg => ih g (S.desc _ hg)

private lemma smooth_submodule {G M : Type} {gG : Grp G}
    (mM : GMod gG M) (S : NormalDescSystem gG) : IsGSubmod mM (IsSmooth mM S) := by
  refine ⟨⟨0, fun g _ => mM.act_zero g⟩, ?_, ?_, ?_⟩
  · rintro x y ⟨i, hx⟩ ⟨j, hy⟩
    refine ⟨max i j, fun h hh => ?_⟩
    rw [mM.act_add, fixed_later (Nat.le_max_left i j) hx h hh,
      fixed_later (Nat.le_max_right i j) hy h hh]
  · rintro x ⟨i, hx⟩
    exact ⟨i, fun h hh => by rw [mM.act_neg, hx h hh]⟩
  · rintro g x ⟨i, hx⟩
    refine ⟨i, fun h hh => ?_⟩
    have hinv : gG.inv (gG.inv g) = g := by
      calc
        gG.inv (gG.inv g) = gG.mul (gG.inv (gG.inv g)) (gG.mul (gG.inv g) g) := by
          rw [gG.inv_mul, gG.mul_one]
        _ = g := by rw [← gG.mul_assoc, gG.inv_mul, gG.one_mul]
    have hc := S.normal i (gG.inv g) hh
    rw [hinv] at hc
    have he : gG.mul g (gG.mul (gG.mul (gG.inv g) h) g) = gG.mul h g := by
      rw [← gG.mul_assoc, ← gG.mul_assoc, gG.mul_inv, gG.one_mul]
    rw [← mM.act_mul, ← he, mM.act_mul, hx _ hc]

private lemma smooth_map {G M N : Type} {gG : Grp G} {mM : GMod gG M}
    {mN : GMod gG N} {S : NormalDescSystem gG} (f : GModHom mM mN)
    {x : M} (hx : IsSmooth mM S x) : IsSmooth mN S (f.toFun x) := by
  obtain ⟨i, hi⟩ := hx
  exact ⟨i, fun h hh => by rw [← f.map_act, hi h hh]⟩

private lemma smooth_reflect {G M N : Type} {gG : Grp G} {mM : GMod gG M}
    {mN : GMod gG N} {S : NormalDescSystem gG} (f : GModHom mM mN)
    (hf : ∀ x y, f.toFun x = f.toFun y → x = y)
    {x : M} (hx : IsSmooth mN S (f.toFun x)) : IsSmooth mM S x := by
  obtain ⟨i, hi⟩ := hx
  exact ⟨i, fun h hh => hf _ _ (by rw [f.map_act, hi h hh])⟩

private lemma smooth_cofinal {G M : Type} {gG : Grp G} (mM : GMod gG M)
    (S T : NormalDescSystem gG) (h : CofinalSystems S T) (m : M) :
    IsSmooth mM S m ↔ IsSmooth mM T m := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := h.1 i
    exact ⟨j, fun g hg => hi g (hj g hg)⟩
  · rintro ⟨j, hj⟩
    obtain ⟨i, hi⟩ := h.2 j
    exact ⟨i, fun g hg => hj g (hi g hg)⟩

private def castObj (D : SeqDirSys) {i j : Nat} (e : i = j) (x : D.obj i) : D.obj j :=
  e ▸ x

private lemma step_cast (D : SeqDirSys) {i j : Nat} (e : i = j) (x : D.obj i) :
    D.step j (castObj D e x) = castObj D (congrArg (· + 1) e) (D.step i x) := by
  cases e
  rfl

private lemma trans_at (D : SeqDirSys) (i j d : Nat) (e : i + d = j)
    (h : i ≤ j) (x : D.obj i) :
    trans D i j h x = castObj D e (iterStep D i d x) := by
  have he : j - i = d := by omega
  subst d
  rfl

private lemma trans_self (D : SeqDirSys) (i : Nat) (h : i ≤ i) (x : D.obj i) :
    trans D i i h x = x :=
  trans_at D i i 0 rfl h x

private lemma trans_next (D : SeqDirSys) {i j : Nat} (h : i ≤ j)
    (h' : i ≤ j + 1) (x : D.obj i) :
    trans D i (j + 1) h' x = D.step j (trans D i j h x) := by
  rw [trans_at D i (j + 1) ((j - i) + 1)
    (congrArg (· + 1) (Nat.add_sub_of_le h)) h' x]
  exact (step_cast D (Nat.add_sub_of_le h) (iterStep D i (j - i) x)).symm

private lemma trans_comp (D : SeqDirSys) {i j k : Nat} (h : i ≤ j) (h' : j ≤ k)
    (x : D.obj i) :
    trans D j k h' (trans D i j h x) = trans D i k (Nat.le_trans h h') x := by
  induction h' with
  | refl => exact trans_self D j _ _
  | @step k hk ih =>
    rw [trans_next D hk, trans_next D (Nat.le_trans h hk), ih]

private def colimSetoid (D : SeqDirSys) : Setoid (Sigma D.obj) where
  r := ColimRel D
  iseqv := by
    refine ⟨fun a => ⟨a.1, Nat.le_refl _, Nat.le_refl _, rfl⟩, ?_, ?_⟩
    · rintro a b ⟨k, ha, hb, h⟩
      exact ⟨k, hb, ha, h.symm⟩
    · rintro a b c ⟨k, ha, hb, h⟩ ⟨l, hb', hc, h'⟩
      have hk := Nat.le_max_left k l
      have hl := Nat.le_max_right k l
      refine ⟨max k l, Nat.le_trans ha hk, Nat.le_trans hc hl, ?_⟩
      rw [← trans_comp D ha hk, h, trans_comp D hb hk,
        ← trans_comp D hb' hl, h', trans_comp D hc hl]

private lemma insertion_eq (D : SeqDirSys) {i j : Nat} {x : D.obj i} {y : D.obj j} :
    colimIn D i x = colimIn D j y ↔
      ∃ (k : Nat) (hi : i ≤ k) (hj : j ≤ k), trans D i k hi x = trans D j k hj y :=
  ⟨fun h => @Quotient.exact _ (colimSetoid D) ⟨i, x⟩ ⟨j, y⟩ h,
    fun h => Quot.sound h⟩

private lemma insertion_move (D : SeqDirSys) {i j : Nat} (h : i ≤ j) (x : D.obj i) :
    colimIn D j (trans D i j h x) = colimIn D i x :=
  (insertion_eq D).2 ⟨j, Nat.le_refl _, h, trans_self D j _ _⟩

private lemma colim_ind {D : SeqDirSys} {P : Colim D → Prop} (z : Colim D)
    (h : ∀ i x, P (colimIn D i x)) : P z :=
  Quot.inductionOn z (fun ⟨i, x⟩ => h i x)

private lemma cofinal_le (φ : CofinalSeq) {i j : Nat} (h : i ≤ j) : φ.fn i ≤ φ.fn j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (φ.mono _)

private lemma trans_sub (D : SeqDirSys) (φ : CofinalSeq) {i j : Nat} (h : i ≤ j)
    (x : (subDirSys D φ).obj i) :
    trans (subDirSys D φ) i j h x =
      trans D (φ.fn i) (φ.fn j) (cofinal_le φ h) x := by
  induction h with
  | refl =>
    exact (trans_self (subDirSys D φ) i _ x).trans (trans_self D (φ.fn i) _ x).symm
  | @step j h ih =>
    exact (trans_next (subDirSys D φ) h _ x).trans
      ((congrArg (trans D (φ.fn j) (φ.fn (j + 1)) (φ.mono j)) ih).trans
        (trans_comp D (cofinal_le φ h) (φ.mono j) x))

private lemma cofinal_colim (D : SeqDirSys) (φ : CofinalSeq) :
    ∃ (toColim : Colim (subDirSys D φ) → Colim D)
      (fromColim : Colim D → Colim (subDirSys D φ)),
      (∀ j x, toColim (colimIn (subDirSys D φ) j x) = colimIn D (φ.fn j) x) ∧
      (∀ y, toColim (fromColim y) = y) ∧
      (∀ x, fromColim (toColim x) = x) := by
  let toColim : Colim (subDirSys D φ) → Colim D :=
    Quot.lift (fun a : Sigma (subDirSys D φ).obj => colimIn D (φ.fn a.1) a.2) (by
      rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, hi, hj, h⟩
      exact (insertion_eq D).2 ⟨φ.fn k, cofinal_le φ hi, cofinal_le φ hj,
        (trans_sub D φ hi x).symm.trans (h.trans (trans_sub D φ hj y))⟩)
  have hinj : ∀ x y, toColim x = toColim y → x = y := by
    intro x y
    refine colim_ind (P := fun x => toColim x = toColim y → x = y) x fun i a => ?_
    refine colim_ind (P := fun y => toColim (colimIn (subDirSys D φ) i a) = toColim y →
      colimIn (subDirSys D φ) i a = y) y fun j b => ?_
    intro h
    change colimIn D (φ.fn i) a = colimIn D (φ.fn j) b at h
    obtain ⟨k, hi, hj, hk⟩ := (insertion_eq D).1 h
    let l := max (max i j) (φ.cofinalIdx k)
    have hil : i ≤ l := Nat.le_trans (Nat.le_max_left i j) (Nat.le_max_left _ _)
    have hjl : j ≤ l := Nat.le_trans (Nat.le_max_right i j) (Nat.le_max_left _ _)
    have hkl : k ≤ φ.fn l :=
      Nat.le_trans (φ.cofinal_le k) (cofinal_le φ (Nat.le_max_right _ _))
    apply (insertion_eq (subDirSys D φ)).2
    refine ⟨l, hil, hjl, ?_⟩
    have h' := congrArg (trans D k (φ.fn l) hkl) hk
    exact (trans_sub D φ hil a).trans ((trans_comp D hi hkl a).symm.trans
      (h'.trans ((trans_comp D hj hkl b).trans (trans_sub D φ hjl b).symm)))
  have hsurj : ∀ y, ∃ x, toColim x = y := by
    intro y
    refine colim_ind (P := fun y => ∃ x, toColim x = y) y fun i a => ?_
    exact ⟨colimIn (subDirSys D φ) (φ.cofinalIdx i) (trans D i _ (φ.cofinal_le i) a),
      insertion_move D (φ.cofinal_le i) a⟩
  exact ⟨toColim, fun y => Classical.choose (hsurj y), fun _ _ => rfl,
    fun y => Classical.choose_spec (hsurj y),
    fun x => hinj _ _ (Classical.choose_spec (hsurj (toColim x)))⟩

private lemma restriction_eval {M : Type} (ab : AbGrp M) (p : Nat) (f : SubgroupZHom ab) :
    (resZHom ab p f).toFun 1 = nsmul ab p (f.toFun 1) := by
  change f.toFun ((p : Int) * 1) = _
  rw [Int.mul_one]
  induction p with
  | zero =>
    change f.toFun 0 = ab.zero
    have h := f.map_add 0 0
    change f.toFun 0 = ab.add (f.toFun 0) (f.toFun 0) at h
    calc
      f.toFun 0 = ab.add (f.toFun 0) (ab.add (f.toFun 0) (ab.neg (f.toFun 0))) := by
        rw [ab.add_neg, ab.add_comm, ab.zero_add]
      _ = ab.zero := by rw [← ab.add_assoc, ← h, ab.add_neg]
  | succ k ih =>
    change f.toFun ((k : Int) + 1) = ab.add (nsmul ab k (f.toFun 1)) (f.toFun 1)
    rw [f.map_add, ih]

private lemma const_cast {M : Type} (ab : AbGrp M) (p : Nat)
    {i j : Nat} (e : i = j) (x : M) : castObj (mulPDirSys ab p) e x = x := by
  cases e
  rfl

private lemma const_iter {M : Type} (ab : AbGrp M) (p i k : Nat) (x : M) :
    iterStep (mulPDirSys ab p) i k x = iterFn (nsmul ab p) k x := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (nsmul ab p) ih

private lemma const_trans {M : Type} (ab : AbGrp M) (p : Nat)
    {i j : Nat} (h : i ≤ j) (x : M) :
    trans (mulPDirSys ab p) i j h x = iterFn (nsmul ab p) (j - i) x :=
  (const_cast ab p (Nat.add_sub_of_le h) _).trans (const_iter ab p i (j - i) x)

private lemma const_in_eq {M : Type} (ab : AbGrp M) (p : Nat) {i j : Nat} {x y : M} :
    colimIn (mulPDirSys ab p) i x = colimIn (mulPDirSys ab p) j y ↔
      ∃ (k : Nat), i ≤ k ∧ j ≤ k ∧
        iterFn (nsmul ab p) (k - i) x = iterFn (nsmul ab p) (k - j) y := by
  constructor
  · intro h
    obtain ⟨k, hi, hj, hk⟩ := (insertion_eq (mulPDirSys ab p)).1 h
    exact ⟨k, hi, hj, (const_trans ab p hi x).symm.trans (hk.trans (const_trans ab p hj y))⟩
  · rintro ⟨k, hi, hj, hk⟩
    exact (insertion_eq (mulPDirSys ab p)).2
      ⟨k, hi, hj, (const_trans ab p hi x).trans (hk.trans (const_trans ab p hj y).symm)⟩

private lemma torsion_colim {M : Type} (ab : AbGrp M) (p : Nat)
    (hp : ∀ x : M, nsmul ab p x = ab.zero) (z w : Colim (mulPDirSys ab p)) : z = w := by
  refine colim_ind (P := fun z => z = w) z fun i x => ?_
  refine colim_ind (P := fun w => colimIn (mulPDirSys ab p) i x = w) w fun j y => ?_
  let k := max i j + 1
  have hi : i < k := Nat.lt_succ_of_le (Nat.le_max_left _ _)
  have hj : j < k := Nat.lt_succ_of_le (Nat.le_max_right _ _)
  have vanish (n : Nat) (hn : 0 < n) (a : M) : iterFn (nsmul ab p) n a = ab.zero := by
    cases n with
    | zero => omega
    | succ n => exact hp _
  exact (const_in_eq ab p).2 ⟨k, Nat.le_of_lt hi, Nat.le_of_lt hj,
    (vanish (k - i) (by omega) x).trans (vanish (k - j) (by omega) y).symm⟩

private lemma iter_comm {M : Type} (f : M → M) (k : Nat) (m : M) :
    iterFn f k (f m) = f (iterFn f k m) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg f ih

private lemma zero_injective {M : Type} (ab : AbGrp M) (p : Nat)
    (hp : ∀ x y, nsmul ab p x = nsmul ab p y → x = y) (x y : M)
    (h : colimIn (mulPDirSys ab p) 0 x = colimIn (mulPDirSys ab p) 0 y) : x = y := by
  obtain ⟨k, _, _, hk⟩ := (const_in_eq ab p).1 h
  have cancel (d : Nat) (hd : iterFn (nsmul ab p) d x = iterFn (nsmul ab p) d y) :
      x = y := by
    induction d with
    | zero => exact hd
    | succ d ih => exact ih (hp _ _ hd)
  exact cancel (k - 0) hk

private lemma mul_colim {M : Type} (ab : AbGrp M) (p : Nat)
    (hp : ∀ x y, nsmul ab p x = nsmul ab p y → x = y) :
    ∃ mulP : Colim (mulPDirSys ab p) → Colim (mulPDirSys ab p),
      (∀ i m, mulP (colimIn (mulPDirSys ab p) i m) =
        colimIn (mulPDirSys ab p) i (nsmul ab p m)) ∧
      (∀ z w, mulP z = mulP w → z = w) ∧
      (∀ z, ∃ w, mulP w = z) ∧
      (∀ z, ∃ (k : Nat) (m : M), iterFn mulP k z = colimIn (mulPDirSys ab p) 0 m) := by
  let mulP : Colim (mulPDirSys ab p) → Colim (mulPDirSys ab p) :=
    Quot.lift (fun a : Sigma (mulPDirSys ab p).obj =>
      colimIn (mulPDirSys ab p) a.1 (nsmul ab p a.2)) (by
        rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, hi, hj, h⟩
        have hxy := (const_trans ab p hi x).symm.trans (h.trans (const_trans ab p hj y))
        exact (const_in_eq ab p).2 ⟨k, hi, hj,
          (iter_comm (nsmul ab p) (k - i) x).trans
            ((congrArg (nsmul ab p) hxy).trans (iter_comm (nsmul ab p) (k - j) y).symm)⟩)
  refine ⟨mulP, fun i m => rfl, ?_, ?_, ?_⟩
  · intro z w
    refine colim_ind (P := fun z => mulP z = mulP w → z = w) z fun i x => ?_
    refine colim_ind (P := fun w => mulP (colimIn (mulPDirSys ab p) i x) = mulP w →
      colimIn (mulPDirSys ab p) i x = w) w fun j y => ?_
    intro h
    change colimIn (mulPDirSys ab p) i (nsmul ab p x) =
      colimIn (mulPDirSys ab p) j (nsmul ab p y) at h
    obtain ⟨k, hi, hj, hk⟩ := (const_in_eq ab p).1 h
    apply (const_in_eq ab p).2
    exact ⟨k, hi, hj, hp _ _ ((iter_comm (nsmul ab p) (k - i) x).symm.trans
      (hk.trans (iter_comm (nsmul ab p) (k - j) y)))⟩
  · intro z
    refine colim_ind (P := fun z => ∃ w, mulP w = z) z fun i x => ?_
    refine ⟨colimIn (mulPDirSys ab p) (i + 1) x, ?_⟩
    change colimIn (mulPDirSys ab p) (i + 1) (nsmul ab p x) =
      colimIn (mulPDirSys ab p) i x
    apply (const_in_eq ab p).2
    refine ⟨i + 1, Nat.le_refl _, Nat.le_succ _, ?_⟩
    rw [Nat.sub_self, show i + 1 - i = 1 by omega]
    rfl
  · have himage (k i : Nat) (x : M) :
        iterFn mulP k (colimIn (mulPDirSys ab p) i x) =
          colimIn (mulPDirSys ab p) i (iterFn (nsmul ab p) k x) := by
      induction k with
      | zero => rfl
      | succ k ih => exact congrArg mulP ih
    intro z
    refine colim_ind (P := fun z => ∃ (k : Nat) (m : M),
      iterFn mulP k z = colimIn (mulPDirSys ab p) 0 m) z fun i x => ?_
    refine ⟨i, x, (himage i i x).trans ((const_in_eq ab p).2 ?_)⟩
    refine ⟨i, Nat.le_refl _, Nat.zero_le _, ?_⟩
    rw [Nat.sub_self, Nat.sub_zero]
    rfl

private lemma int_nsmul (p : Nat) (a : Int) : nsmul intAb p a = (p : Int) * a := by
  induction p with
  | zero => exact (Int.zero_mul a).symm
  | succ k ih =>
    change nsmul intAb k a + a = ((k : Int) + 1) * a
    rw [ih, Int.add_mul, Int.one_mul]

private lemma fin_nsmul (p : Nat) (hp : 0 < p) (k : Nat) (a : Fin p) :
    (nsmul (finModAb p hp) k a).val = (k * a.val) % p := by
  induction k with
  | zero => simp [nsmul, finModAb]
  | succ k ih =>
    change ((nsmul (finModAb p hp) k a).val + a.val) % p = ((k + 1) * a.val) % p
    rw [ih, Nat.mod_add_mod, Nat.succ_mul]

private lemma examples (p : Nat) (hp : 2 ≤ p) :
    (∀ a b : Int, colimIn (mulPDirSys intAb p) 0 a = colimIn (mulPDirSys intAb p) 0 b → a = b) ∧
    (colimIn (mulPDirSys intAb p) 0 (1 : Int) ≠ colimIn (mulPDirSys intAb p) 0 (0 : Int)) ∧
    (∀ x y : Colim (mulPDirSys (finModAb p (by omega)) p), x = y) := by
  have hinj := zero_injective intAb p (by
    intro a b h
    rw [int_nsmul, int_nsmul] at h
    exact Int.eq_of_mul_eq_mul_left (by omega) h)
  refine ⟨hinj, fun h => Int.one_ne_zero (hinj 1 0 h), ?_⟩
  apply torsion_colim
  intro a
  apply Fin.ext
  rw [fin_nsmul]
  exact Nat.mul_mod_right p a.val

end OMA.S_mo_321546_proof

open OMA.S_mo_321546 OMA.S_mo_321546_proof in
theorem OMA.solution : type_of% @OMA.S_mo_321546.main := by
  refine ⟨?_, ⟨fun _ _ _ => smooth_cofinal, cofinal_colim⟩,
    ⟨fun _ => restriction_eval, fun _ => torsion_colim, ?_⟩, examples⟩
  · intro G M gG mM S
    refine ⟨smooth_submodule mM S, fun N mN f h n => smooth_map f (h n), ?_⟩
    intro A B C mA mB mC f g hf hexact
    have hiff (a : A) : IsSmooth mA S a ↔ IsSmooth mB S (f.toFun a) :=
      ⟨smooth_map f, smooth_reflect f hf⟩
    refine ⟨hiff, fun b hb => (hexact b).trans ?_⟩
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, (hiff a).2 hb, rfl⟩
    · rintro ⟨a, _, ha⟩
      exact ⟨a, ha⟩
  · intro M ab p hp
    exact ⟨zero_injective ab p hp, mul_colim ab p hp⟩
