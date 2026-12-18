import OMAStatements.S_mo_415372
import Mathlib.Logic.Equiv.Basic

open OMA.S_mo_415372
namespace Entry
variable (K : CharNeTwoField) {m k : Nat}

lemma az (x : K.Carrier) : K.add x K.zero = x := by
  rw [K.add_comm, K.zero_add]

lemma cancel (x y : K.Carrier) : K.add (K.add x y) (K.neg y) = x := by
  rw [K.add_assoc, K.add_neg, az]

lemma mz (x : K.Carrier) : K.mul x K.zero = K.zero := by
  have h := K.left_distrib x K.zero K.zero
  rw [K.zero_add] at h
  exact (cancel K _ _).symm.trans ((congrArg (fun z => K.add z (K.neg (K.mul x K.zero))) h.symm).trans (K.add_neg _))

lemma zm (x : K.Carrier) : K.mul K.zero x = K.zero := by
  rw [K.mul_comm, mz]

lemma mo (x : K.Carrier) : K.mul x K.one = x := by
  rw [K.mul_comm, K.one_mul]

lemma sumZ {n : Nat} (f : Fin n → K.Carrier) (h : ∀ i, f i = K.zero) :
    sumFin K f = K.zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumFin, ih _ (fun i => h _), K.zero_add, h]

lemma single {n : Nat} (f : Fin n → K.Carrier) (a : Fin n)
    (h : ∀ i, i ≠ a → f i = K.zero) : sumFin K f = f a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    rw [sumFin]
    by_cases ha : a.val < n
    · rw [ih _ ⟨a.val, ha⟩ (fun i hi => h _ (fun e => hi (Fin.ext (congrArg (@Fin.val (n+1)) e)))),
          h ⟨n, Nat.lt_succ_self n⟩ (by intro e; have := congrArg Fin.val e; simp at this; omega), az]
    · have e : a = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by simp; omega)
      subst a
      rw [sumZ K _ (fun i => h _ (by intro e; have := congrArg Fin.val e; simp at this; omega)),
        K.zero_add]

def L (p : Fin m → Fin m) (d : Fin m → K.Carrier) : Mat K m m :=
  fun i j => if j = p i then d i else K.zero

def R (p : Fin m → Fin m) (d : Fin m → K.Carrier) : Mat K m m :=
  fun i j => L K p d j i

lemma left (p d) (M : Mat K m k) (i j) :
    matMul K (L K p d) M i j = K.mul (d i) (M (p i) j) := by
  unfold matMul
  rw [single K _ (p i) (by intro t ht; simp [L, ht, zm])]
  simp [L]

lemma right (p d) (M : Mat K m k) (i j) :
    matMul K M (R K p d) i j = K.mul (d j) (M i (p j)) := by
  unfold matMul
  rw [single K _ (p j) (by intro t ht; simp [R, L, ht, mz])]
  simp [R, L, K.mul_comm]

lemma units (p : Fin m → Fin m) (d e : Fin m → K.Carrier)
    (hp : ∀ i, p (p i) = i) (hd : ∀ i, K.mul (d i) (e (p i)) = K.one) :
    matMul K (L K p d) (L K p e) = matId K m ∧
    matMul K (R K p e) (R K p d) = matId K m := by
  constructor <;> funext i j
  · rw [left]
    by_cases h : i = j <;> simp [L, hp, matId, ← Fin.ext_iff, h, eq_comm, hd, mz]
  · rw [right]
    by_cases h : i = j <;> simp [R, L, hp, matId, ← Fin.ext_iff, h, hd, mz]

def Stable (P : Mat K m k → Mat K m k → Prop) : Prop :=
  (∀ X Y U V, P X Y → P U V → P (matAdd K X U) (matAdd K Y V)) ∧
  (∀ c X Y, P X Y → P (matSmul K c X) (matSmul K c Y)) ∧
  (∀ D E A B, matMul K D E = matId K m → matMul K E D = matId K m →
    matMul K A B = matId K k → matMul K B A = matId K k →
    ∀ X Y, P X Y → P (matMul K (matMul K D X) B) (matMul K (matMul K D Y) B))

def act (p : Fin m → Fin m) (q : Fin k → Fin k)
    (d : Fin m → K.Carrier) (e : Fin k → K.Carrier) (M : Mat K m k) : Mat K m k :=
  fun i j => K.mul (e j) (K.mul (d i) (M (p i) (q j)))

variable {K} {P : Mat K m k → Mat K m k → Prop} {X Y : Mat K m k}

lemma move (s : Stable K P) (h : P X Y) (p q d e)
    (hp : ∀ i, p (p i) = i) (hq : ∀ j, q (q j) = j)
    (hd : ∀ i, d i ≠ K.zero) (he : ∀ j, e j ≠ K.zero) :
    P (act K p q d e X) (act K p q d e Y) := by
  have aux {n : Nat} (f : Fin n → Fin n) (w : Fin n → K.Carrier)
      (hf : ∀ i, f (f i) = i) (hw : ∀ i, w i ≠ K.zero) :
      ∃ v : Fin n → K.Carrier, (∀ i, K.mul (w i) (v (f i)) = K.one) ∧
        (∀ i, K.mul (v i) (w (f i)) = K.one) := by
    refine ⟨fun i => K.inv (w (f i)), ?_, ?_⟩
    · intro i; dsimp; rw [hf, K.mul_inv_cancel _ (hw _)]
    · intro i; rw [K.mul_comm, K.mul_inv_cancel _ (hw _)]
  obtain ⟨u, hu, hu'⟩ := aux p d hp hd
  obtain ⟨v, hv, hv'⟩ := aux q e hq he
  have g := s.2.2 _ _ _ _ (units K p d u hp hu).1 (units K p u d hp hu').1
    (units K q e v hq hv).2 (units K q v e hq hv').2 X Y h
  have eq (M : Mat K m k) : matMul K (matMul K (L K p d) M) (R K q e) = act K p q d e M := by
    funext i j
    rw [right, left]
    rfl
  rwa [eq, eq] at g

def weight (K : CharNeTwoField) (a i : Fin m) :=
  if i = a then K.add K.one K.one else K.one

lemma nz (a i : Fin m) : weight K a i ≠ K.zero := by
  unfold weight
  split
  · exact K.two_ne_zero
  · exact K.one_ne_zero

lemma diff (a i : Fin m) (x : K.Carrier) :
    K.add (K.mul (weight K a i) x) (K.mul (K.neg K.one) x) =
      if i = a then x else K.zero := by
  have h : K.add x (K.mul (K.neg K.one) x) = K.zero := by
    rw [K.mul_comm]
    have g := K.left_distrib x K.one (K.neg K.one)
    rw [K.add_neg, mz, mo] at g
    exact g.symm
  unfold weight
  split
  · rw [K.mul_comm, K.left_distrib, mo, K.add_assoc, h, az]
  · rw [K.one_mul, h]

def cell (K : CharNeTwoField) (a : Fin m) (b : Fin k) (x : K.Carrier) : Mat K m k :=
  fun i j => if j = b then (if i = a then x else K.zero) else K.zero

lemma isolate (s : Stable K P) (h : P X Y) (a : Fin m) (b : Fin k) :
    P (cell K a b (X a b)) (cell K a b (Y a b)) := by
  let row (M : Mat K m k) : Mat K m k := fun i j => if i = a then M i j else K.zero
  have hr (M : Mat K m k) :
      matAdd K (act K id id (weight K a) (fun _ => K.one) M)
        (matSmul K (K.neg K.one) M) = row M := by
    funext i j
    simp only [matAdd, act, matSmul, id, K.one_mul, diff, row]
  have r := s.1 _ _ _ _ (move s h id id (weight K a) (fun _ => K.one)
    (fun _ => rfl) (fun _ => rfl) (nz a) (fun _ => K.one_ne_zero))
    (s.2.1 (K.neg K.one) _ _ h)
  rw [hr, hr] at r
  have hc (M : Mat K m k) :
      matAdd K (act K id id (fun _ => K.one) (weight K b) (row M))
        (matSmul K (K.neg K.one) (row M)) = cell K a b (M a b) := by
    funext i j
    simp only [matAdd, act, matSmul, id, K.one_mul, diff]
    by_cases hi : i = a <;> by_cases hj : j = b <;> simp [row, cell, hi, hj]
  have c := s.1 _ _ _ _ (move s r id id (fun _ => K.one) (weight K b)
    (fun _ => rfl) (fun _ => rfl) (fun _ => K.one_ne_zero) (nz b))
    (s.2.1 (K.neg K.one) _ _ r)
  rwa [hc, hc] at c

lemma transfer (s : Stable K P) (h : P X Y) (a : Fin m) (b : Fin k)
    (i : Fin m) (j : Fin k) :
    P (cell K i j (X a b)) (cell K i j (Y a b)) := by
  have g := move s h (Equiv.swap i a) (Equiv.swap j b) (fun _ => K.one) (fun _ => K.one)
    (Equiv.swap_apply_self _ _) (Equiv.swap_apply_self _ _)
    (fun _ => K.one_ne_zero) (fun _ => K.one_ne_zero)
  simpa only [act, Equiv.swap_apply_left, K.one_mul] using isolate s g i j

lemma scale (a : Fin m) (b : Fin k) (x y : K.Carrier) :
    matSmul K y (cell K a b x) = cell K a b (K.mul y x) := by
  funext i j
  by_cases hi : i = a <;> by_cases hj : j = b <;> simp [matSmul, cell, hi, hj, mz]

lemma simple (a : Fin m) (b : Fin k) (F : Mat K m k → Mat K m k)
    (l : IsLinearMap K F) (e : IsLeviEquivariant K F) :
    ∃ c : K.Carrier, (∀ M, F M = matSmul K c M) ∧
      (∀ d : K.Carrier, (∀ M, F M = matSmul K d M) → d = c) := by
  have s : Stable K (fun X Y => F X = Y) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro X _ U _ rfl rfl
      exact l.1 X U
    · rintro c X _ rfl
      exact l.2 c X
    · rintro D E A B h₁ h₂ h₃ h₄ X _ rfl
      exact e D E A B h₁ h₂ h₃ h₄ X
  let T := cell K a b K.one
  refine ⟨F T a b, ?_, ?_⟩
  · intro M
    funext i j
    have g : F (cell K a b (M i j)) = cell K a b (F M i j) :=
      transfer s (X := M) rfl i j a b
    have u := l.2 (M i j) (cell K a b K.one)
    rw [scale, mo, g] at u
    have v := congrFun (congrFun u a) b
    change F M i j = K.mul (F T a b) (M i j)
    rw [K.mul_comm]
    simpa only [cell, if_true, matSmul, T] using v
  · intro d hd
    have g := congrFun (congrFun (hd T) a) b
    simpa [matSmul, T, cell, mo] using g.symm

lemma assemble {W : Mat K m k → Prop} (w : IsInvariantSubspace K W)
    (M : Mat K m k) {n : Nat} (f : Fin m → Fin k → Fin n)
    (h : ∀ t, W (fun i j => if f i j = t then M i j else K.zero)) : W M := by
  have aux (r : Nat) (hr : r ≤ n) :
      W (fun i j => if (f i j).val < r then M i j else K.zero) := by
    induction r with
    | zero => simp; exact w.1
    | succ r ih =>
      have g := w.2.1 _ _ (ih (by omega)) (h ⟨r, hr⟩)
      convert g using 1
      funext i j
      have he : f i j = ⟨r, hr⟩ ↔ (f i j).val = r := Fin.ext_iff
      simp only [matAdd, he]
      split <;> split <;> split <;> first | omega | rw [K.zero_add] | rw [az]
  simpa only [Fin.isLt, if_true] using aux n (Nat.le_refl n)

lemma irreducible (W : Mat K m k → Prop) (w : IsInvariantSubspace K W)
    (h : ∃ M, W M ∧ M ≠ matZero K m k) (N : Mat K m k) : W N := by
  obtain ⟨M, hM, hn⟩ := h
  let _ := K.decEq
  have ex : ∃ a b, M a b ≠ K.zero := by
    apply Decidable.byContradiction
    intro g
    apply hn
    funext i j
    exact Decidable.byContradiction (fun u => g ⟨i, j, u⟩)
  obtain ⟨a,b,hab⟩ := ex
  have s : Stable K (fun X _ => W X) := by
    exact ⟨fun X _ U _ => w.2.1 X U, fun c X _ => w.2.2.1 c X,
      fun D E A B h₁ h₂ h₃ h₄ X _ => w.2.2.2 D E A B h₁ h₂ h₃ h₄ X⟩
  apply assemble w N (fun i _ => i)
  intro i
  apply assemble w _ (fun _ j => j)
  intro j
  have g : W (cell K i j (M a b)) := transfer s (X := M) (Y := M) hM a b i j
  have u := w.2.2.1 (K.mul (N i j) (K.inv (M a b))) _ g
  rw [scale, K.mul_assoc, K.mul_comm (K.inv _), K.mul_inv_cancel _ hab, mo] at u
  convert u using 1
  funext x y
  by_cases hx : x = i <;> by_cases hy : y = j <;> simp [cell, hx, hy]

def three : CharNeTwoField where
  Carrier := Fin 3
  decEq := inferInstance
  zero := 0
  one := 1
  add := (· + ·)
  neg := fun x => ⟨(3 - x.val) % 3, by omega⟩
  mul := (· * ·)
  inv := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  one_ne_zero := by decide
  two_ne_zero := by decide
  mul_inv_cancel := by decide

lemma chern (a b : Int) : ¬ (a + b = 3 ∧ a * b = 3) := by
  rintro ⟨h, g⟩
  rcases Int.le_total a b with hab | hab
  · have t := Int.mul_nonneg (show 0 ≤ b - a by omega) (show 0 ≤ b - a by omega)
    have eq : (b - a) * (b - a) = -3 := by grind
    omega
  · have t := Int.mul_nonneg (show 0 ≤ a - b by omega) (show 0 ≤ a - b by omega)
    have eq : (a - b) * (a - b) = -3 := by grind
    omega

end Entry

open Entry

theorem OMA.solution : type_of% @OMA.S_mo_415372.main := by
  refine ⟨?_, ?_, ⟨chern, ⟨2, 2, 2, by decide⟩⟩, ⟨three, trivial⟩⟩
  · intro K m k hm hk
    let a : Fin m := ⟨0, hm⟩
    let b : Fin k := ⟨0, hk⟩
    refine ⟨simple a b, ?_, irreducible, ?_⟩
    · intro F l e idem
      obtain ⟨c, hc, uniq⟩ := simple a b F l e
      have cc : K.mul c c = c := by
        apply uniq
        intro M
        calc
          F M = F (F M) := (idem M).symm
          _ = matSmul K c (matSmul K c M) := by rw [hc (F M), hc M]
          _ = matSmul K (K.mul c c) M := by
            funext i j
            exact (K.mul_assoc _ _ _).symm
      let _ := K.decEq
      by_cases z : c = K.zero
      · left
        intro M
        rw [hc, z]
        funext i j
        exact zm K _
      · right
        have u : c = K.one := by
          calc
            c = K.mul c K.one := (mo K c).symm
            _ = K.mul c (K.mul c (K.inv c)) := by rw [K.mul_inv_cancel _ z]
            _ = K.one := by rw [← K.mul_assoc, cc, K.mul_inv_cancel _ z]
        intro M
        rw [hc, u]
        funext i j
        exact K.one_mul _
    · rintro ⟨W, w, h, N, hn⟩
      exact hn (irreducible W w h N)
  · intro k n hk hn
    unfold grassmannRank grassmannDeg
    refine ⟨Nat.mul_pos hk (Nat.sub_pos_of_lt hn), by omega, ?_⟩
    rw [show n - (n - k) = k by omega, Nat.mul_comm]
