import OMAStatements.S_mo_439120
import Mathlib

open OMA.S_mo_439120
namespace PolyProof

variable {F A : Type}

abbrev groupOf (G : AbGroup A) : AddCommGroup A where
  toZero := ⟨G.zero⟩
  toAdd := ⟨G.add⟩
  toNeg := ⟨G.neg⟩
  nsmul := @nsmulRec A ⟨G.zero⟩ ⟨G.add⟩
  zsmul := @zsmulRec A ⟨G.zero⟩ ⟨G.add⟩ ⟨G.neg⟩ (@nsmulRec A ⟨G.zero⟩ ⟨G.add⟩)
  add_assoc := G.add_assoc
  add_comm := G.add_comm
  zero_add := G.zero_add
  add_zero x := (G.add_comm x G.zero).trans (G.zero_add x)
  neg_add_cancel := G.add_left_neg

abbrev R (G : AbGroup A) (C B : (F → A) → Prop) (x y : Subtype C) :=
  B (fun i => G.add (x.val i) (G.neg (y.val i)))

abbrev Q (G : AbGroup A) (C B : (F → A) → Prop) := Quot (R G C B)

def Canon (G : AbGroup A) (C B : (F → A) → Prop) (H : AbGroup (Q G C B)) :=
  (∀ z : Subtype C, (∀ i, z.val i = G.zero) → H.zero = Quot.mk _ z) ∧
  (∀ a b s : Subtype C, (∀ i, s.val i = G.add (a.val i) (b.val i)) →
    H.add (Quot.mk _ a) (Quot.mk _ b) = Quot.mk _ s)

lemma canonical (G : AbGroup A) (C B : (F → A) → Prop)
    (cz : C (fun _ => G.zero))
    (ca : ∀ a b, C a → C b → C (fun i => G.add (a i) (b i)))
    (cn : ∀ a, C a → C (fun i => G.neg (a i)))
    (bn : ∀ a, B a → B (fun i => G.neg (a i))) :
    ∃ H, Canon G C B H := by
  let := groupOf G
  let z : Subtype C := ⟨_, cz⟩
  let plus (a b : Subtype C) : Subtype C := ⟨_, ca _ _ a.2 b.2⟩
  let minus (a : Subtype C) : Subtype C := ⟨_, cn _ a.2⟩
  have move (a b c : Subtype C) (h : R G C B b c) :
      R G C B (plus a b) (plus a c) := by
    change B (fun i => a.val i + b.val i + -(a.val i + c.val i))
    convert h using 1
    funext i
    change _ = b.val i + -c.val i
    abel
  have comm (a b : Subtype C) : plus a b = plus b a :=
    Subtype.ext (funext fun i => G.add_comm _ _)
  let H : AbGroup (Q G C B) := {
    zero := Quot.mk _ z
    add := Quot.map₂ plus (by
      intro a b c h
      exact move _ _ _ h)
      (by
        intro a b c h
        rw [comm a c, comm b c]
        exact move _ _ _ h)
    neg := Quot.map minus (by
      intro a b h
      change B (fun i => -a.val i + - -b.val i)
      convert bn _ h using 1
      funext i
      change _ = -(a.val i + -b.val i)
      abel)
    add_assoc := by
      rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
      exact congrArg (Quot.mk (R G C B)) (show plus (plus a b) c = plus a (plus b c)
        from Subtype.ext (funext fun i => G.add_assoc _ _ _))
    add_comm := by
      rintro ⟨a⟩ ⟨b⟩
      exact congrArg (Quot.mk (R G C B)) (comm a b)
    zero_add := by
      rintro ⟨a⟩
      exact congrArg (Quot.mk (R G C B)) (show plus z a = a from
        Subtype.ext (funext fun i => G.zero_add _))
    add_left_neg := by
      rintro ⟨a⟩
      exact congrArg (Quot.mk (R G C B)) (show plus (minus a) a = z from
        Subtype.ext (funext fun i => G.add_left_neg _)) }
  exact ⟨H, fun a h => congrArg (Quot.mk (R G C B))
    (show z = a from Subtype.ext (funext h).symm),
    fun a b s h => congrArg (Quot.mk (R G C B))
      (show plus a b = s from Subtype.ext (funext h).symm)⟩

lemma linear (G : AbGroup A) (l : List F) (w : F → Int) (a b : F → A) :
    listSum G (l.map fun i => zSmul G (w i) (G.add (a i) (b i))) =
      G.add (listSum G (l.map fun i => zSmul G (w i) (a i)))
        (listSum G (l.map fun i => zSmul G (w i) (b i))) := by
  let := groupOf G
  have hn (n : Nat) (x y : A) :
      natSmul G n (x + y) = natSmul G n x + natSmul G n y := by
    induction n with
    | zero => exact (G.zero_add _).symm
    | succ n ih =>
      change x + y + natSmul G n (x + y) =
        x + natSmul G n x + (y + natSmul G n y)
      rw [ih]
      abel
  have hz (m : Int) (x y : A) :
      zSmul G m (G.add x y) = G.add (zSmul G m x) (zSmul G m y) := by
    cases m with
    | ofNat n => exact hn n x y
    | negSucc n =>
      change -natSmul G (n+1) (x + y) = -natSmul G (n+1) x + -natSmul G (n+1) y
      rw [hn, neg_add]
  induction l with
  | nil => exact (G.zero_add _).symm
  | cons i l ih =>
    simp only [List.map_cons, listSum]
    rw [ih, hz]
    exact add_add_add_comm (zSmul G (w i) (a i)) _ _ _

variable {n : Nat}

lemma makeGroup (P : PolytopalComplex n) (G : AbGroup A) (k j : Int)
    (D : (P.Face → A) → P.Face → A)
    (hd : ∀ a b i, D (fun x => G.add (a x) (b x)) i = G.add (D a i) (D b i)) :
    ∃ H, Canon G (fun c => IsChain P G k c ∧ ∀ i, D c i = G.zero)
      (fun c => IsChain P G k c ∧ ∃ b, IsChain P G j b ∧ ∀ i, D b i = c i) H := by
  let := groupOf G
  have dz (i) : D 0 i = 0 := by
    have e : D (0 + 0) i = D 0 i + D 0 i := hd 0 0 i
    rw [zero_add] at e
    exact (add_left_cancel (show D 0 i + 0 = D 0 i + D 0 i by rw [add_zero]; exact e)).symm
  have dn (a i) : D (-a) i = -D a i := by
    have e : D (-a + a) i = D (-a) i + D a i := hd (-a) a i
    rw [neg_add_cancel, dz] at e
    exact neg_eq_of_add_eq_zero_left e.symm |>.symm
  have sn (m a) (ha : IsChain P G m a) : IsChain P G m (-a) := by
    intro x h
    change -a x = 0
    rw [ha x h]
    exact neg_zero
  apply canonical
  · exact ⟨fun _ _ => rfl, dz⟩
  · rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
    constructor
    · intro i h
      dsimp only
      rw [ha i h, hb i h, G.zero_add]
    · intro i
      rw [hd, ea, eb, G.zero_add]
  · rintro a ⟨ha, ea⟩
    refine ⟨sn _ _ ha, fun i => ?_⟩
    change D (-a) i = 0
    rw [dn, ea]
    exact neg_zero
  · rintro a ⟨ha, b, hb, e⟩
    refine ⟨sn _ _ ha, -b, sn _ _ hb, fun i => ?_⟩
    rw [dn, e]
    rfl

lemma hom (P : PolytopalComplex n) (G : AbGroup A) (k : Int) :
    ∃ H, IsCanonicalHomologyGroup P G k H :=
  makeGroup P G k (k+1) (boundaryFn P G)
    (fun a b i => linear G P.faces (fun x => P.inc x i) a b)

lemma transfer (G : AbGroup A) {C B C' B' : (F → A) → Prop}
    (hc : C = C') (hb : B = B') (H : AbGroup (Q G C B)) (h : Canon G C B H) :
    ∃ K, Canon G C' B' K ∧ Nonempty (AbGroupIso H K) := by
  subst C' B'
  exact ⟨H, h, ⟨⟨⟨id, fun _ _ => rfl⟩, ⟨id, fun _ _ => rfl⟩,
    fun _ => rfl, fun _ => rfl⟩⟩⟩

lemma chainEq (P : PolytopalComplex n) (G : AbGroup A) (k j : Int)
    (hj : j = n - k) :
    IsChain P G k = IsChain (dualComplex P) G j := by
  funext c
  apply propext
  constructor <;> intro h i hi <;> apply h i <;>
    have := P.dim_le i <;> simp only [dualComplex] at * <;> omega

lemma toDual (P : PolytopalComplex n) (G : AbGroup A) (k j : Int) (hj : j = n - k)
    (H : AbGroup (Homology P G k)) (h : IsCanonicalHomologyGroup P G k H) :
    ∃ K, IsCanonicalCohomologyGroup (dualComplex P) G j K ∧ Nonempty (AbGroupIso H K) := by
  apply transfer G (C := IsCycle P G k) (B := IsBoundary P G k)
    (C' := IsCocycle (dualComplex P) G j) (B' := IsCoboundary (dualComplex P) G j)
    _ _ H h
  · unfold IsCycle IsCocycle
    rw [chainEq P G k j hj]
    rfl
  · unfold IsBoundary IsCoboundary
    rw [chainEq P G k j hj, chainEq P G (k+1) (j-1) (by omega)]
    rfl

lemma fromCo (P : PolytopalComplex n) (G : AbGroup A) (k : Int) :
    ∃ C H, IsCanonicalCohomologyGroup P G k C ∧
      IsCanonicalHomologyGroup (dualComplex P) G (n-k) H ∧ Nonempty (AbGroupIso C H) := by
  obtain ⟨C, h⟩ := makeGroup P G k (k-1) (coboundaryFn P G)
    (fun a b i => linear G P.faces (P.inc i) a b)
  refine ⟨C, ?_⟩
  suffices ∃ H, IsCanonicalHomologyGroup (dualComplex P) G (n-k) H ∧
      Nonempty (AbGroupIso C H) by
    obtain ⟨H, hH⟩ := this
    exact ⟨H, h, hH⟩
  apply transfer G (C := IsCocycle P G k) (B := IsCoboundary P G k)
    (C' := IsCycle (dualComplex P) G (n-k)) (B' := IsBoundary (dualComplex P) G (n-k))
    _ _ C h
  · unfold IsCocycle IsCycle
    rw [chainEq P G k (n-k) rfl]
    rfl
  · unfold IsCoboundary IsBoundary
    rw [chainEq P G k (n-k) rfl, chainEq P G (k-1) (n-k+1) (by omega)]
    rfl

lemma strict (P : PolytopalComplex n) (l : List P.Face) :
    IsStrictChain P l ↔ l ≠ [] ∧ l.IsChain (fun x y => P.le x y ∧ ¬ P.le y x) := by
  induction l with
  | nil => simp [IsStrictChain]
  | cons x l ih =>
    cases l with
    | nil => simp [IsStrictChain]
    | cons y l =>
      have e : (P.le x y ∧ x ≠ y) ↔ P.le x y ∧ ¬ P.le y x :=
        ⟨fun ⟨h, ne⟩ => ⟨h, fun h' => ne (P.le_antisymm x y h h')⟩,
         fun ⟨h, hn⟩ => ⟨h, fun eq => hn (eq ▸ P.le_refl x)⟩⟩
      simp only [IsStrictChain, List.isChain_cons_cons, ih, ne_eq, List.cons_ne_nil,
        not_false_eq_true, true_and, ← and_assoc, e]

lemma rev (P : PolytopalComplex n) (l : List P.Face) :
    IsStrictChain P l ↔ IsStrictChain (dualComplex P) l.reverse := by
  refine (strict P l).trans (Iff.trans ?_ (strict (dualComplex P) l.reverse).symm)
  simp only [dualComplex, List.isChain_reverse, ne_eq, List.reverse_eq_nil_iff]

lemma count (P : PolytopalComplex n) (k : Nat) (hk : k ≤ n) :
    faceCount (dualComplex P) k = faceCount P (n-k) := by
  have e : (fun x => decide (n - P.dim x = k)) = (fun x => decide (P.dim x = n-k)) := by
    funext x
    have := P.dim_le x
    simp only [decide_eq_decide]
    omega
  unfold faceCount
  exact congrArg (fun f => (P.faces.filter f).length) e

lemma parity (m r : Nat) (h : r ≤ m) :
    (if (m-r) % 2 = 0 then (1:Int) else -1) =
    (if m % 2 = 0 then (1:Int) else -1) * (if r % 2 = 0 then 1 else -1) := by
  split_ifs <;> omega

lemma euler (P : PolytopalComplex n) :
    eulerChar (dualComplex P) = (if n % 2 = 0 then 1 else -1) * eulerChar P := by
  simp only [eulerChar, dualComplex]
  induction P.faces with
  | nil => simp [listSum, zAbGroup]
  | cons x l ih =>
    have add (a b) : zAbGroup.add a b = a + b := rfl
    simp only [List.map_cons, listSum, ih, add, mul_add]
    exact congrArg (· + _) (parity n _ (P.dim_le x))

-- The existential clause only specifies the counts and groups.
-- Use disjoint incident pairs and two isolated cells, without cube incidence.
inductive Cell
  | low | high
  | v (i : Fin 7) | e (i : Fin 7)
  | w (i : Fin 5) | t (i : Fin 5)
  deriving DecidableEq

open Cell

def cells : List Cell :=
  [low, high] ++ List.ofFn v ++ List.ofFn e ++ List.ofFn w ++ List.ofFn t

def rank : Cell → Nat
  | low | v _ => 0
  | e _ | w _ => 1
  | high | t _ => 2

def up : Cell → Option Cell
  | v i => some (e i)
  | w i => some (t i)
  | _ => none

lemma step {x y : Cell} (h : up x = some y) :
    rank y = rank x + 1 ∧ up y = none := by
  cases x <;> simp [up] at h <;> subst y <;> exact ⟨rfl,rfl⟩

def inc (x y : Cell) : Int := if up y = some x then 1 else 0

lemma sumZero (l : List F) (f : F → Int) (h : ∀ i ∈ l, f i = 0) :
    listSum zAbGroup (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, listSum, h i (by simp), ih (fun j hj => h j (by simp [hj]))]; rfl

def model : PolytopalComplex 2 where
  Face := Cell
  faces := cells
  faces_nodup := by decide
  faces_complete x := by cases x <;> simp [cells] <;> decide +revert
  dim := rank
  dim_le x := by cases x <;> simp [rank]
  le x y := x = y ∨ up x = some y
  le_refl _ := Or.inl rfl
  le_antisymm x y h g := by
    rcases h with h | h
    · exact h
    rcases g with g | g
    · exact g.symm
    rw [(step h).2] at g
    contradiction
  le_trans x y z h g := by
    rcases h with rfl | h
    · exact g
    rcases g with rfl | g
    · exact Or.inr h
    rw [(step h).2] at g
    contradiction
  le_dim x y h := by
    rcases h with rfl | h
    · exact le_rfl
    · rw [(step h).1]; omega
  inc := inc
  inc_support x y h := by
    by_cases g : up y = some x
    · exact ⟨(step g).1, Or.inr g⟩
    · simp [inc, g] at h
  inc_unit x y d h := by
    rcases h with rfl | h
    · omega
    · left; simp [inc,h]
  inc_sq_zero x y := by
    apply sumZero
    intro z _
    by_cases h : up y = some z
    · simp [inc, (step h).2]
    · simp [inc, h]
  diamond x y d h := by
    rcases h with rfl | h
    · omega
    · have := (step h).1
      omega

lemma single (l : List Cell) (nd : l.Nodup) (x : Cell) (hx : x ∈ l)
    (f : Cell → Int) (h : ∀ i, i ≠ x → f i = 0) :
    listSum zAbGroup (l.map f) = f x := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons, listSum]
    by_cases ha : a = x
    · subst a
      rw [sumZero l f (fun i hi => h i (by rintro rfl; exact nd.1 hi))]
      exact Int.add_zero _
    · rw [h a ha, ih nd.2 ((List.mem_cons.mp hx).resolve_left (Ne.symm ha))]
      exact Int.zero_add _

lemma bd (a : Cell → Int) (y : Cell) :
    boundaryFn model zAbGroup a y = (up y).elim 0 a := by
  change listSum zAbGroup (cells.map fun x => zSmul zAbGroup (inc x y) (a x)) = _
  cases hy : up y with
  | none =>
    apply sumZero
    intro i _
    simp only [inc, hy, reduceCtorEq, if_false]
    rfl
  | some x =>
    rw [single cells model.faces_nodup x (model.faces_complete x) _ (by
      intro i hi
      simp only [inc, hy, Option.some.injEq, Ne.symm hi, if_false]
      rfl)]
    simp only [inc, hy, if_true]
    exact Int.add_zero _

abbrev Z (k : Int) := {a : Cell → Int // IsCycle model zAbGroup k a}

lemma support {k : Int} (a : Z k) (x : Cell) (hx : (rank x : Int) ≠ k) : a.val x = 0 :=
  a.property.1 x hx

lemma upper {k : Int} (a : Z k) (x y : Cell) (h : up x = some y) : a.val y = 0 := by
  have g : boundaryFn model zAbGroup a.val x = 0 := a.property.2 x
  rw [bd, h] at g
  exact g

def liftCell (a : Cell → Int) : Cell → Int
  | e i => a (v i)
  | t i => a (w i)
  | _ => 0

lemma rel {k : Int} (a b : Z k) :
    HomologyRel model zAbGroup k a b ↔
      a.val low = b.val low ∧ a.val high = b.val high := by
  let d := fun x => a.val x + -b.val x
  change IsBoundary model zAbGroup k d ↔ _
  constructor
  · rintro ⟨_, c, _, h⟩
    have hl := (bd c low).symm.trans (h low)
    have hh := (bd c high).symm.trans (h high)
    change 0 = a.val low + -b.val low at hl
    change 0 = a.val high + -b.val high at hh
    omega
  · rintro ⟨hl, hh⟩
    have hd (x) (hx : (rank x : Int) ≠ k) : d x = 0 := by
      simp [d, support a x hx, support b x hx]
    refine ⟨hd, liftCell d, ?_, ?_⟩
    · change ∀ x : Cell, (rank x : Int) ≠ k + 1 → liftCell d x = 0
      intro x hx
      cases x <;> simp only [liftCell] <;> try rfl
      all_goals apply hd; simp only [rank] at *; omega
    · intro x
      change Cell at x
      refine (bd (liftCell d) x).trans ?_
      change _ = a.val x + -b.val x
      have he (i) : a.val (e i) = 0 := upper a (v i) _ rfl
      have ht (i) : a.val (t i) = 0 := upper a (w i) _ rfl
      have he' (i) : b.val (e i) = 0 := upper b (v i) _ rfl
      have ht' (i) : b.val (t i) = 0 := upper b (w i) _ rfl
      cases x <;> simp [up, liftCell, d, hl, hh, he, ht, he', ht']

def rep (p q : Int) : Cell → Int
  | low => p
  | high => q
  | _ => 0

def reprZ (k p q : Int) (hp : k ≠ 0 → p = 0) (hq : k ≠ 2 → q = 0) : Z k :=
  ⟨rep p q, by
    constructor
    · change ∀ x : Cell, (rank x : Int) ≠ k → rep p q x = 0
      intro x hx
      cases x <;> simp only [rep] <;> try rfl
      · exact hp (Ne.symm hx)
      · exact hq (Ne.symm hx)
    · intro x
      change Cell at x
      refine (bd (rep p q) x).trans ?_
      cases x <;> rfl⟩

lemma classify (k : Int) (T : AbGroup A) (f : Z k → A)
    (s : A → Z k) (hs : ∀ a, f (s a) = a)
    (hf : ∀ a b, f a = f b ↔ a.val low = b.val low ∧ a.val high = b.val high)
    (ha : ∀ a b c, (∀ i, c.val i = a.val i + b.val i) → f c = T.add (f a) (f b)) :
    ∃ H, IsCanonicalHomologyGroup model zAbGroup k H ∧ Nonempty (AbGroupIso H T) := by
  obtain ⟨H, h⟩ := hom model zAbGroup k
  let m : Homology model zAbGroup k → A :=
    Quot.lift f (fun a b e => (hf a b).mpr ((rel a b).mp e))
  let r : A → Homology model zAbGroup k := fun x => Quot.mk _ (s x)
  have mr (x) : m (r x) = x := hs x
  have rm (x) : r (m x) = x := by
    induction x using Quot.ind with
    | _ a => exact Quot.sound ((rel (s (f a)) a).mpr ((hf _ _).mp (hs _)))
  have add (x y) : m (H.add x y) = T.add (m x) (m y) := by
    refine Quot.induction_on₂ x y ?_
    intro a b
    have hc : IsCycle model zAbGroup k (fun i => a.val i + b.val i) := by
      constructor
      · intro i hi
        change a.val i + b.val i = 0
        rw [support a i hi, support b i hi, add_zero]
      · intro i
        exact (linear zAbGroup model.faces (fun x => model.inc x i) a.val b.val).trans
          (by change zAbGroup.add (boundaryFn model zAbGroup a.val i)
                (boundaryFn model zAbGroup b.val i) = _
              rw [a.property.2, b.property.2, zAbGroup.zero_add])
    let c : Z k := ⟨_, hc⟩
    rw [h.2 a b c (fun _ => rfl)]
    exact ha a b c (fun _ => rfl)
  refine ⟨H, h, ⟨⟨⟨m, add⟩, ⟨r, ?_⟩, rm, mr⟩⟩⟩
  intro x y
  apply Function.LeftInverse.injective (show Function.LeftInverse r m from rm)
  rw [mr, add, mr, mr]

def back {B D : Type} {G : AbGroup A} {H : AbGroup B} {T : AbGroup D}
    (i : AbGroupIso G H) (j : AbGroupIso G T) : AbGroupIso H T where
  toHom := ⟨j.toHom.toFun ∘ i.invHom.toFun, by
    intro x y
    simp only [Function.comp_apply, i.invHom.map_add, j.toHom.map_add]⟩
  invHom := ⟨i.toHom.toFun ∘ j.invHom.toFun, by
    intro x y
    simp only [Function.comp_apply, j.invHom.map_add, i.toHom.map_add]⟩
  left_inv := by
    intro x
    simp only [Function.comp_apply, j.left_inv, i.right_inv]
  right_inv := by
    intro x
    simp only [Function.comp_apply, i.left_inv, j.right_inv]

lemma dualResult (k j : Int) (hj : j = (2:Nat) - k) (T : AbGroup A)
    (h : ∃ H, IsCanonicalHomologyGroup model zAbGroup k H ∧ Nonempty (AbGroupIso H T)) :
    ∃ C, IsCanonicalCohomologyGroup (dualComplex model) zAbGroup j C ∧
      Nonempty (AbGroupIso C T) := by
  obtain ⟨H, hh, ⟨f⟩⟩ := h
  obtain ⟨C, hc, ⟨g⟩⟩ := toDual model zAbGroup k j hj H hh
  exact ⟨C, hc, ⟨back g f⟩⟩

end PolyProof

open PolyProof

theorem OMA.solution : type_of% @OMA.S_mo_439120.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n P A G k
    obtain ⟨H, h⟩ := hom P G k
    obtain ⟨K, hc, i⟩ := toDual P G k (n-k) rfl H h
    exact ⟨⟨H, K, h, hc, i⟩, fromCo P G k⟩
  · intro n P l
    refine ⟨rev P l, fun σ => and_congr (rev P l) ?_⟩
    exact iff_of_eq (congrArg (fun o => o = some σ) (List.getLast?_reverse (l := l)).symm)
  · exact fun _ P => ⟨count P, euler P⟩
  · have h0 := classify 0 zAbGroup (fun a => a.val Cell.low)
      (fun x => reprZ 0 x 0 (by simp) (by simp)) (fun _ => rfl)
      (by
        intro a b
        have h (c : Z 0) : c.val Cell.high = 0 := support c _ (by decide)
        simp [h]) (fun _ _ _ h => h _)
    have h1 := classify 1 unitAbGroup (fun _ => ())
      (fun _ => reprZ 1 0 0 (by simp) (by simp)) (fun _ => rfl)
      (by
        intro a b
        have h (c : Z 1) : c.val Cell.high = 0 := support c _ (by decide)
        have g (c : Z 1) : c.val Cell.low = 0 := support c _ (by decide)
        simp [h, g]) (fun _ _ _ _ => rfl)
    have h2 := classify 2 zAbGroup (fun a => a.val Cell.high)
      (fun x => reprZ 2 0 x (by simp) (by simp)) (fun _ => rfl)
      (by
        intro a b
        have h (c : Z 2) : c.val Cell.low = 0 := support c _ (by decide)
        simp [h]) (fun _ _ _ h => h _)
    exact ⟨model, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, h0, h1, h2, dualResult 0 2 rfl _ h0,
      dualResult 1 1 rfl _ h1, dualResult 2 0 rfl _ h2⟩
