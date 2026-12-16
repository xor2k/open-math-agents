import OMAStatements.S_mo_146936

open OMA.S_mo_146936

namespace TwBridge

variable {K : Type} (F : BaseField K)

lemma az (a : K) : F.add a F.zero = a := by rw [F.add_comm, F.zero_add]

lemma nn (a : K) : F.neg (F.neg a) = a := by
  calc
    _ = F.add (F.neg (F.neg a)) (F.add (F.neg a) a) := by rw [F.add_left_neg, az]
    _ = a := by rw [← F.add_assoc, F.add_left_neg, F.zero_add]

lemma nz : F.neg F.zero = F.zero := by
  have h := F.add_left_neg F.zero
  rwa [az] at h

lemma mz (a : K) : F.mul a F.zero = F.zero := by
  have h := F.left_distrib a F.zero F.zero
  rw [F.zero_add] at h
  have e := congrArg (F.add (F.neg (F.mul a F.zero))) h
  rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at e
  exact e.symm

lemma zm (a : K) : F.mul F.zero a = F.zero := by rw [F.mul_comm, mz]

lemma invEq (a b : K) (h : F.add a b = F.zero) : a = F.neg b := by
  calc
    a = F.add a (F.add b (F.neg b)) := by rw [F.add_comm b, F.add_left_neg, az]
    _ = _ := by rw [← F.add_assoc, h, F.zero_add]

lemma mn (a b : K) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply invEq
  rw [← F.left_distrib, F.add_left_neg, mz]

lemma swap (a b c d : K) :
    F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
  rw [F.add_assoc, ← F.add_assoc b, F.add_comm b, F.add_assoc c, F.add_assoc]

lemma na (a b : K) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm
  apply invEq
  rw [swap, F.add_left_neg, F.add_left_neg, F.zero_add]

lemma sub0 (a b : K) : fSub F a b = F.zero ↔ a = b := by
  constructor
  · intro h
    exact (invEq F a _ h).trans (nn F b)
  · rintro rfl
    unfold fSub
    rw [F.add_comm, F.add_left_neg]

lemma sc {n : Nat} {f g : Nat → K} (h : ∀ i, i < n → f i = g i) :
    matSum F n f = matSum F n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [matSum, matSum, ih (fun i hi => h i (by omega)), h n (by omega)]

lemma sz {n : Nat} {f : Nat → K} (h : ∀ i, i < n → f i = F.zero) :
    matSum F n f = F.zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [matSum, ih (fun i hi => h i (by omega)), h n (by omega), F.zero_add]

lemma sa (n : Nat) (f g : Nat → K) :
    matSum F n (fun k => F.add (f k) (g k)) = F.add (matSum F n f) (matSum F n g) := by
  induction n with
  | zero => exact (F.zero_add _).symm
  | succ n ih => simp only [matSum, ih, swap F (matSum F n f) (matSum F n g)]

lemma sn (n : Nat) (f : Nat → K) :
    matSum F n (fun k => F.neg (f k)) = F.neg (matSum F n f) := by
  induction n with
  | zero => exact (nz F).symm
  | succ n ih => simp only [matSum, ih, na]

lemma ms (a : K) (n : Nat) (f : Nat → K) :
    F.mul a (matSum F n f) = matSum F n (fun k => F.mul a (f k)) := by
  induction n with
  | zero => exact mz F a
  | succ n ih => simp only [matSum, F.left_distrib, ih]

lemma sm (a : K) (n : Nat) (f : Nat → K) :
    F.mul (matSum F n f) a = matSum F n (fun k => F.mul (f k) a) := by
  rw [F.mul_comm, ms]
  exact sc F (fun _ _ => F.mul_comm _ _)

lemma exchange (m n : Nat) (f : Nat → Nat → K) :
    matSum F m (fun i => matSum F n (f i)) =
    matSum F n (fun j => matSum F m (fun i => f i j)) := by
  induction m with
  | zero => exact (sz F (fun _ _ => rfl)).symm
  | succ m ih => simp only [matSum, ih, sa]

lemma square (A B : TwistedCpx F) (r : Int) (f : Nat → Nat → K) (i j : Nat)
    (hi : i < B.size) (hj : j < A.size) :
    twDiffMat F A B (r+1) (twDiffMat F A B r f) i j = F.zero := by
  have l : matSum F B.size (fun k => F.mul (B.delta i k)
      (matSum F B.size (fun t => F.mul (B.delta k t) (f t j)))) = F.zero := by
    simp only [ms, ← F.mul_assoc]
    rw [exchange]
    apply sz
    intro t ht
    rw [← sm, B.mc_eq i t hi ht, zm]
  have u : matSum F A.size (fun k => F.mul
      (matSum F A.size (fun t => F.mul (f i t) (A.delta t k))) (A.delta k j)) = F.zero := by
    simp only [sm, F.mul_assoc]
    rw [exchange]
    apply sz
    intro t ht
    rw [← ms, A.mc_eq t j ht hj, mz]
  have cross : matSum F B.size (fun k => F.mul (B.delta i k)
      (matSum F A.size (fun t => F.mul (f k t) (A.delta t j)))) =
      matSum F A.size (fun t => F.mul
      (matSum F B.size (fun k => F.mul (B.delta i k) (f k t))) (A.delta t j)) := by
    simp only [ms, sm, F.mul_assoc]
    rw [exchange]
  have rd (a b c : K) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
    rw [F.mul_comm, F.left_distrib, F.mul_comm c, F.mul_comm c]
  have nm (a b : K) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
    rw [F.mul_comm, mn, F.mul_comm]
  unfold twDiffMat fSub signTwist
  by_cases h : r % 2 = 0
  · have h' : (r+1) % 2 ≠ 0 := by omega
    simp only [if_pos h, if_neg h', nn, F.left_distrib, rd, mn, nm, sa, sn,
      l, u, cross, F.zero_add, nz, az, F.add_left_neg]
  · have h' : (r+1) % 2 = 0 := by omega
    simp only [if_neg h, if_pos h', nn, F.left_distrib, rd, sa, l, u, cross, F.zero_add, az]
    rw [F.add_comm, F.add_left_neg]

variable {F} (C : BoundedCpx F)

def total : Nat → Nat
  | 0 => 0
  | k+1 => total k + C.dim (C.hi - (k : Int))

def off (n : Int) := total C (C.hi - n).toNat
def len := off C (C.lo - 1)
def pos (n : Int) (i : Nat) := off C n + i

lemma step (n : Int) : off C (n-1) = off C n + C.dim n := by
  unfold off
  by_cases h : n ≤ C.hi
  · rw [show (C.hi - (n-1)).toNat = (C.hi - n).toNat + 1 by omega, total,
      show C.hi - ((C.hi - n).toNat : Int) = n by omega]
  · rw [C.bounded n (by omega), show (C.hi - (n-1)).toNat = 0 by omega,
      show (C.hi - n).toNat = 0 by omega, Nat.add_zero]

lemma monoOff {m n : Int} (h : m ≤ n) : off C n ≤ off C m := by
  have aux (a b : Nat) (hab : a ≤ b) : total C a ≤ total C b := by
    induction b with
    | zero => have : a = 0 := by omega
              rw [this]
              exact Nat.le_refl _
    | succ b ih =>
      by_cases e : a = b+1
      · rw [e]
        exact Nat.le_refl _
      · rw [total]
        exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
  exact aux _ _ (by omega)

lemma before {m n : Int} {i : Nat} (h : n < m) (hi : i < C.dim m) :
    pos C m i < off C n := by
  have e := monoOff C (m := n) (n := m-1) (by omega)
  rw [step] at e
  unfold pos
  omega

lemma valid {n : Int} {i : Nat} (hi : i < C.dim n) : pos C n i < len C := by
  apply before C _ hi
  by_cases h : n < C.lo
  · rw [C.bounded n (.inl h)] at hi
    omega
  · omega

structure Grid where
  deg : Nat → Int
  range : ∀ i, i < len C → off C (deg i) ≤ i ∧ i < off C (deg i) + C.dim (deg i)

lemma gridExists : Nonempty (Grid C) := by
  have aux (k : Nat) : ∃ d : Nat → Int, ∀ i, i < total C k →
      off C (d i) ≤ i ∧ i < off C (d i) + C.dim (d i) := by
    induction k with
    | zero => exact ⟨fun _ => 0, fun i h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨d,hd⟩ := ih
      refine ⟨fun i => if i < total C k then d i else C.hi - k, ?_⟩
      intro i hi
      rw [total] at hi
      dsimp only
      split
      · exact hd i ‹_›
      · rw [show off C (C.hi - k) = total C k by
              unfold off
              rw [show (C.hi - (C.hi - k)).toNat = k by omega]]
        omega
  obtain ⟨d,hd⟩ := aux (C.hi - (C.lo-1)).toNat
  exact ⟨⟨d,hd⟩⟩

variable {C} (G : Grid C)

def idx (i : Nat) := i - off C (G.deg i)

lemma inside {i : Nat} (hi : i < len C) : idx G i < C.dim (G.deg i) := by
  have := G.range i hi
  unfold idx
  omega

lemma locate {i : Nat} (hi : i < len C) : pos C (G.deg i) (idx G i) = i := by
  exact Nat.add_sub_of_le (G.range i hi).1

lemma degree {n : Int} {i : Nat} (hi : i < C.dim n) : G.deg (pos C n i) = n := by
  have h := G.range _ (valid C hi)
  by_cases e : G.deg (pos C n i) < n
  · have := before C e hi
    omega
  by_cases e' : n < G.deg (pos C n i)
  · have h' := before C e' (inside G (valid C hi))
    rw [locate G (valid C hi)] at h'
    exact False.elim (Nat.not_lt_of_le (Nat.le_add_right _ _) h')
  omega

lemma indexAt {n : Int} {i : Nat} (hi : i < C.dim n) : idx G (pos C n i) = i := by
  unfold idx
  rw [degree G hi]
  exact Nat.add_sub_cancel_left _ _

lemma cover (G : Grid C) {i : Nat} (hi : i < len C) : ∃ n a, a < C.dim n ∧ i = pos C n a :=
  ⟨G.deg i, idx G i, inside G hi, (locate G hi).symm⟩

lemma slice (n : Int) (f : Nat → K)
    (h : ∀ i, i < len C → G.deg i ≠ n → f i = F.zero) :
    matSum F (len C) f = matSum F (C.dim n) (fun k => f (pos C n k)) := by
  by_cases e : C.dim n = 0
  · rw [e, matSum]
    apply sz
    intro i hi
    apply h i hi
    intro he
    have := inside G hi
    rw [he,e] at this
    omega
  have bound : off C n + C.dim n ≤ len C := by
    have := valid C (n := n) (i := C.dim n - 1) (by omega)
    unfold pos at this
    omega
  have tail (m : Nat) (hm : off C n + C.dim n ≤ m) (hm' : m ≤ len C) :
      matSum F m f = matSum F (off C n + C.dim n) f := by
    induction m with
    | zero => rw [show off C n + C.dim n = 0 by omega]
    | succ m ih =>
      by_cases he : off C n + C.dim n = m+1
      · rw [he]
      have hv : f m = F.zero := by
        apply h m (by omega)
        intro he'
        have hh := G.range m (by omega)
        rw [he'] at hh
        omega
      rw [matSum, hv, az, ih (by omega) (by omega)]
  rw [tail _ bound (Nat.le_refl _)]
  have start : matSum F (off C n) f = F.zero := by
    apply sz
    intro i hi
    apply h i (by omega)
    intro he
    have hh := G.range i (by omega)
    rw [he] at hh
    omega
  generalize C.dim n = d
  induction d with
  | zero => exact start
  | succ d ih =>
    rw [Nat.add_succ, matSum, matSum, ih]
    rfl

variable {A B D : BoundedCpx F} (X : Grid A) (Y : Grid B) (Z : Grid D)

def block (r : Int) (f : Int → Nat → Nat → K) (i j : Nat) :=
  if i < len B ∧ j < len A ∧ Y.deg i = X.deg j + r then
    f (X.deg j) (idx Y i) (idx X j)
  else F.zero

lemma entry (r : Int) (f : Int → Nat → Nat → K) {m n : Int} {i j : Nat}
    (hi : i < B.dim m) (hj : j < A.dim n) :
    block X Y r f (pos B m i) (pos A n j) =
      if m = n+r then f n i j else F.zero := by
  simp only [block, valid B hi, valid A hj, degree Y hi, degree X hj,
    indexAt Y hi, indexAt X hj, true_and]

lemma product (r s : Int) (f g : Int → Nat → Nat → K) {m n : Int} {i j : Nat}
    (hi : i < D.dim m) (hj : j < A.dim n) :
    matSum F (len B) (fun k => F.mul (block Y Z s g (pos D m i) k)
      (block X Y r f k (pos A n j))) =
    if m = n+r+s then
      matSum F (B.dim (n+r)) (fun k => F.mul (g (n+r) i k) (f n k j))
    else F.zero := by
  rw [slice Y (n+r)]
  · split
    · rename_i he
      apply sc
      intro k hk
      rw [entry Y Z _ _ hi hk, entry X Y _ _ hk hj, if_pos he, if_pos rfl]
    · rename_i he
      apply sz
      intro k hk
      rw [entry Y Z _ _ hi hk, if_neg he, zm]
  · intro k _ h
    have hv : block X Y r f k (pos A n j) = F.zero := by
      unfold block
      rw [degree X hj, if_neg (fun e => h e.2.2)]
    rw [hv, mz]

def twist (G : Grid C) : TwistedCpx F where
  size := len C
  deg := G.deg
  delta := block G G 1 C.d
  supp i j h := by unfold block; rw [if_neg (by omega)]
  deg_one i j h := by
    unfold block at h
    split at h
    · exact (‹_ ∧ _ ∧ _›).2.2
    · exact False.elim (h rfl)
  strict_tri i j h := by
    unfold block at h
    split at h
    · rename_i he
      have hh := before C (n := G.deg j) (m := G.deg i) (by omega) (inside G he.1)
      rw [locate G he.1] at hh
      exact Nat.lt_of_lt_of_le hh (G.range j he.2.1).1
    · exact False.elim (h rfl)
  mc_eq i j hi hj := by
    obtain ⟨m,a,ha,rfl⟩ := cover G hi
    obtain ⟨n,b,hb,rfl⟩ := cover G hj
    rw [product G G G _ _ _ _ ha hb]
    split
    · rename_i he
      rw [show m = n+2 by omega] at ha
      exact C.d_sq n a b ha hb
    · rfl

def pack (r : Int) (f : Int → Nat → Nat → K) : TwHom F (twist X) (twist Y) r where
  mat := block X Y r f
  supp i j h := by
    change len B ≤ i ∨ len A ≤ j at h
    unfold block
    rw [if_neg (by omega)]
  deg_ok i j h := by
    unfold block at h
    split at h
    · exact (‹_ ∧ _ ∧ _›).2.2
    · exact False.elim (h rfl)

def unpack {r : Int} (f : TwHom F (twist X) (twist Y) r) (n : Int) (i j : Nat) :=
  if i < B.dim (n+r) ∧ j < A.dim n then f.mat (pos B (n+r) i) (pos A n j) else F.zero

lemma repack {r : Int} (f : TwHom F (twist X) (twist Y) r) :
    pack X Y r (unpack X Y f) = f := by
  have ext (a b : TwHom F (twist X) (twist Y) r) (e : a.mat = b.mat) : a = b := by
    cases a
    cases b
    cases e
    rfl
  apply ext
  funext i j
  by_cases h : len B ≤ i ∨ len A ≤ j
  · rw [TwHom.supp _ i j h, f.supp i j h]
  obtain ⟨m,a,ha,rfl⟩ := cover Y (i := i) (by omega)
  obtain ⟨n,b,hb,rfl⟩ := cover X (i := j) (by omega)
  change block X Y _ _ _ _ = _
  rw [entry X Y _ _ ha hb]
  split
  · rename_i he
    subst m
    exact if_pos ⟨ha,hb⟩
  · rename_i he
    symm
    apply Classical.byContradiction
    intro hf
    have hh := f.deg_ok _ _ hf
    change Y.deg _ = X.deg _ + r at hh
    rw [degree Y ha, degree X hb] at hh
    exact he hh

lemma dEntry (r : Int) (f : Int → Nat → Nat → K) {m n : Int} {i j : Nat}
    (hi : i < B.dim m) (hj : j < A.dim n) :
    twDiffMat F (twist X) (twist Y) r (block X Y r f) (pos B m i) (pos A n j) =
    if m = n+r+1 then
      fSub F (matSum F (B.dim (n+r)) (fun k => F.mul (B.d (n+r) i k) (f n k j)))
        (signTwist F r (matSum F (A.dim (n+1)) (fun k => F.mul (f (n+1) i k) (A.d n k j))))
    else F.zero := by
  simp only [twDiffMat, twist, product X Y Y _ _ _ _ hi hj, product X X Y _ _ _ _ hi hj,
    show n+1+r = n+r+1 by omega]
  split
  · rfl
  · unfold signTwist
    split <;> simp only [fSub, nz, F.zero_add]

def forward (f : ChainMap F A B) :
    {g : TwHom F (twist X) (twist Y) 0 // IsTwClosed F g} := by
  refine ⟨pack X Y 0 f.f, ?_⟩
  intro i j hi hj
  obtain ⟨m,a,ha,rfl⟩ := cover Y hi
  obtain ⟨n,b,hb,rfl⟩ := cover X hj
  simp only [pack, dEntry X Y _ _ ha hb, Int.add_zero]
  split
  · subst m
    exact (sub0 F _ _).mpr (f.comm n a b ha hb)
  · rfl

def backward (g : {g : TwHom F (twist X) (twist Y) 0 // IsTwClosed F g}) :
    ChainMap F A B where
  f := unpack X Y g.val
  supp n i j h := by unfold unpack; rw [Int.add_zero, if_neg (by omega)]
  comm n i j hi hj := by
    have e : IsTwClosed F (pack X Y 0 (unpack X Y g.val)) := by
      rw [repack]
      exact g.property
    have h := e _ _ (valid B hi) (valid A hj)
    simp only [pack, dEntry X Y _ _ hi hj, Int.add_zero, if_true, sub0] at h
    exact h

lemma leftInv (f : ChainMap F A B) : backward X Y (forward X Y f) = f := by
  have ext (a b : ChainMap F A B) (e : a.f = b.f) : a = b := by
    cases a
    cases b
    cases e
    rfl
  apply ext
  funext n i j
  simp only [backward, unpack, forward, pack, Int.add_zero]
  split
  · rename_i h
    rw [entry X Y _ _ h.1 h.2, Int.add_zero, if_pos rfl]
  · exact (f.supp n i j (by omega)).symm

lemma rightInv (g : {g : TwHom F (twist X) (twist Y) 0 // IsTwClosed F g}) :
    forward X Y (backward X Y g) = g :=
  Subtype.ext (repack X Y g.val)

lemma homotopy (f g : ChainMap F A B) :
    ChainHomotopic F f g ↔ TwHomotopic F (forward X Y f).val (forward X Y g).val := by
  constructor
  · rintro ⟨h,_,hh⟩
    refine ⟨pack X Y (-1) h, ?_⟩
    intro i j hi hj
    obtain ⟨m,a,ha,rfl⟩ := cover Y hi
    obtain ⟨n,b,hb,rfl⟩ := cover X hj
    simp only [forward, pack, entry X Y _ _ ha hb, dEntry X Y _ _ ha hb, Int.add_zero,
      show n + -1 + 1 = n by omega]
    split
    · subst m
      rw [show n + -1 = n - 1 by omega, signTwist, if_neg (by decide), fSub, fSub, nn]
      exact hh n a b ha hb
    · exact (sub0 F _ _).mpr rfl
  · rintro ⟨h,hh⟩
    refine ⟨unpack X Y h, ?_, ?_⟩
    · intro n i j hbad
      unfold unpack
      rw [show n + -1 = n - 1 by omega, if_neg (by omega)]
    · intro n i j hi hj
      have e := hh _ _ (valid B hi) (valid A hj)
      rw [← repack X Y h] at e
      simp only [forward, pack, entry X Y _ _ hi hj, dEntry X Y _ _ hi hj, Int.add_zero,
        show n + -1 + 1 = n by omega, if_true] at e
      rw [show n + -1 = n - 1 by omega, signTwist, if_neg (by decide), fSub, fSub, nn] at e
      exact e

variable (F)

lemma point (m : Int) :
    ∃ f : PeriodicMap F (pointPeriodic F) (shiftPeriodicInt F (2*m) (pointPeriodic F)),
      ¬ PeriodicHomotopic F f (zeroPeriodicMap F _ _) := by
  rw [shiftPeriodicInt, if_pos (by omega)]
  let f : PeriodicMap F (pointPeriodic F) (pointPeriodic F) :=
    { f0 := fun i j => if i = 0 ∧ j = 0 then F.one else F.zero
      f1 := fun _ _ => F.zero
      supp0 := by
        intro i j h
        change 1 ≤ i ∨ 1 ≤ j at h
        rw [if_neg (by omega)]
      supp1 := fun _ _ _ => rfl
      comm0 := fun _ _ h _ => absurd h (Nat.not_lt_zero _)
      comm1 := fun _ _ _ h => absurd h (Nat.not_lt_zero _) }
  refine ⟨f, ?_⟩
  rintro ⟨h,k,e,_⟩
  have he := e 0 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  change fSub F F.one F.zero = F.add F.zero F.zero at he
  rw [F.zero_add, sub0] at he
  exact F.one_ne_zero he

lemma vanish (X Y : BoundedCpx F) : ∃ N : Nat, ∀ n : Int,
    (n > (N : Int) ∨ n < -(N : Int)) →
    ∀ f : ChainMap F X (shiftBounded F n Y),
      ChainHomotopic F f (zeroChainMap F _ _) := by
  refine ⟨(Y.hi-X.lo).toNat + (X.hi-Y.lo).toNat, ?_⟩
  intro n hn f
  refine ⟨fun _ _ _ => F.zero, fun _ _ _ _ => rfl, ?_⟩
  intro m i j hi hj
  change i < Y.dim (m+n) at hi
  by_cases h : m < X.lo ∨ X.hi < m
  · rw [X.bounded m h] at hj
    omega
  · rw [Y.bounded (m+n) (by omega)] at hi
    omega

def binary : BaseField (Fin 2) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := id
  mul := (· * ·)
  inv := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  one_ne_zero := by decide
  mul_inv_cancel := by decide

end TwBridge

open TwBridge

theorem OMA.solution : type_of% @OMA.S_mo_146936.main := by
  refine ⟨fun _ F => square F, ?_, ?_, ?_, Fin 2, ⟨binary⟩⟩
  · intro K F A B
    obtain ⟨X⟩ := gridExists A
    obtain ⟨Y⟩ := gridExists B
    exact ⟨twist X, twist Y, forward X Y, backward X Y,
      leftInv X Y, rightInv X Y, homotopy X Y⟩
  · intro K F
    refine ⟨?_, ?_, ?_⟩
    · simp only [dualMul, zm, mz, F.zero_add]
    · intro h
      rw [simpleResCoboundary, zm]
      exact F.one_ne_zero
    · intro P m hm φ i
      have h := i.isLt
      have e := P.bounded (-m) (by omega)
      omega
  · intro K F
    refine ⟨?_, point F, vanish F, ?_⟩
    · intro X
      simp only [shiftPeriodic, nn]
    · rintro ⟨Phi,h,_⟩
      have e := h (pointPeriodic F) 1
      rw [shiftPeriodicInt, if_pos (by decide)] at e
      have p := congrArg BoundedCpx.lo e
      simp only [shiftBounded] at p
      omega
