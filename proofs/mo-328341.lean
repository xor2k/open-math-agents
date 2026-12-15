import OMAStatements.S_mo_328341
import Mathlib

open OMA.S_mo_328341 Finset
namespace LT
variable {A B : Type} [CommRing A] [CommRing B]

lemma sr (n : ℕ) (f : ℕ → A) : sumRange n f = ∑ i ∈ range n, f i := by
  induction n <;> simp [sumRange, sum_range_succ, *]

lemma extend {m n : ℕ} (h : m ≤ n) (f : ℕ → A)
    (z : ∀ i, m < i → f i = 0) :
    ∑ i ∈ range (m+1), f i = ∑ i ∈ range (n+1), f i := by
  apply sum_subset (range_mono (by omega))
  simp only [mem_range]
  intros
  apply z
  omega

lemma conv (n : ℕ) (f : ℕ → ℕ → B) (x : B) (hx : x^(n+1) = 0) :
    (∑ k ∈ range (n+1), (∑ i ∈ range (k+1), f i (k-i)) * x^k) =
    ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), f i j * x^(i+j) := by
  let t := fun k i j => if i+j = k then f i j * x^k else 0
  trans ∑ k ∈ range (n+1), ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), t k i j
  · refine sum_congr rfl fun k hk => ?_
    simp only [mem_range] at hk
    rw [sum_mul]
    symm
    refine (extend (Nat.le_of_lt_succ hk) (fun i => ∑ j ∈ range (n+1), t k i j)
      (by intros; apply sum_eq_zero; intros; unfold t; rw [if_neg (by omega)])).symm.trans ?_
    refine sum_congr rfl fun i hi => ?_
    simp only [mem_range] at hi
    rw [sum_eq_single_of_mem (k-i) (by simp; omega)]
    · simp [t, Nat.add_sub_of_le (by omega : i ≤ k)]
    · intros
      unfold t
      rw [if_neg (by omega)]
  · rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i+j ≤ n
    · simp [t, Nat.lt_succ_of_le h]
    · rw [pow_eq_zero_of_le (by omega : n+1 ≤ i+j) hx, mul_zero]
      apply sum_eq_zero
      intro k hk
      simp only [mem_range] at hk
      exact if_neg (by omega)

def ev (r : A →+* B) (n : ℕ) (f : FPS A) (x : B) :=
  ∑ i ∈ range (n+1), r (f i) * x^i

def ev₂ (r : A →+* B) (n : ℕ) (F : FPS2 A) (x y : B) :=
  ∑ i ∈ range (n+1), ev r n (F i) y * x^i

variable (r : A →+* B) {n : ℕ} {x y : B}
lemma emul (hx : x^(n+1) = 0) (f g : FPS A) :
    ev r n (fpsMul f g) x = ev r n f x * ev r n g x := by
  simp only [ev, fpsMul, sr, map_sum, map_mul, sum_mul_sum]
  rw [conv n (fun i j => r (f i) * r (g j)) x hx]
  simp only [pow_add, mul_mul_mul_comm (r (f _)) (r (g _))]

lemma epow (hx : x^(n+1) = 0) (f : FPS A) (k : ℕ) :
    ev r n (fpsPow f k) x = (ev r n f x)^k := by
  induction k with
  | zero => simp [fpsPow, ev, fpsOne, apply_ite r, ite_mul]
  | succ k ih => rw [fpsPow, emul r hx, ih, pow_succ]

lemma e₂mul (hx : x^(n+1) = 0) (hy : y^(n+1) = 0) (F G : FPS2 A) :
    ev₂ r n (fps2Mul F G) x y = ev₂ r n F x y * ev₂ r n G x y := by
  have row (k : ℕ) : ev r n (fps2Mul F G k) y =
      ∑ i ∈ range (k+1), ev r n (F i) y * ev r n (G (k-i)) y := by
    simp_rw [← emul r hy]
    simp only [ev, fps2Mul, fpsMul, sr, map_sum, sum_mul]
    rw [sum_comm]
  unfold ev₂
  simp_rw [row]
  rw [conv n (fun i j => ev r n (F i) y * ev r n (G j) y) x hx, sum_mul_sum]
  simp only [pow_add, mul_mul_mul_comm (ev r n (F _) y) (ev r n (G _) y)]

lemma e₂pow (hx : x^(n+1) = 0) (hy : y^(n+1) = 0) (F : FPS2 A) (k : ℕ) :
    ev₂ r n (fps2Pow F k) x y = (ev₂ r n F x y)^k := by
  induction k with
  | zero => simp [fps2Pow, ev₂, ev, fps2One, apply_ite r, ite_mul, ite_and]
  | succ k ih => rw [fps2Pow, e₂mul r hx hy, ih, pow_succ]

variable {f g : FPS A} {F : FPS2 A}
lemma high (hf : f 0 = 0) {i k : ℕ} (h : i < k) : fpsPow f k i = 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [fpsPow, fpsMul, sr]
    apply sum_eq_zero
    intro a ha
    simp only [mem_range] at ha
    by_cases e : a = i
    · simp [e, hf]
    · rw [ih (by omega), zero_mul]

lemma high₂ (hf : F 0 0 = 0) {i j k : ℕ} (h : i+j < k) : fps2Pow F k i j = 0 := by
  induction k generalizing i j with
  | zero => omega
  | succ k ih =>
    rw [fps2Pow, fps2Mul, sr]
    apply sum_eq_zero
    intro a ha
    rw [sr]
    apply sum_eq_zero
    intro b hb
    simp only [mem_range] at ha hb
    by_cases e : a+b = i+j
    · rw [show i-a = 0 by omega, show j-b = 0 by omega, hf, mul_zero]
    · rw [ih (by omega), zero_mul]

lemma enil (hx : x^(n+1) = 0) (hf : f 0 = 0) :
    ev r n f x ^ (n+1) = 0 := by
  rw [← epow r hx, ev]
  apply sum_eq_zero
  intro i hi
  simp [high hf (mem_range.mp hi)]

lemma ec (hx : x^(n+1) = 0) (f : FPS A) (hg : g 0 = 0) :
    ev r n (fpsComp f g) x = ev r n f (ev r n g x) := by
  have e (i : ℕ) (hi : i ≤ n) : fpsComp f g i =
      ∑ k ∈ range (n+1), f k * fpsPow g k i :=
    (sr _ _).trans (extend hi _ (by intro k hk; simp [high hg hk]))
  change _ = ∑ k ∈ range (n+1), r (f k) * ev r n g x ^ k
  simp_rw [← epow r hx]
  simp only [ev, mul_sum]
  rw [sum_comm (s := range (n+1)) (t := range (n+1)) (f := fun k i => r (f k) * (r (fpsPow g k i) * x^i))]
  refine sum_congr rfl fun i hi => ?_
  simp [e i (Nat.le_of_lt_succ (mem_range.mp hi)), map_sum, sum_mul, mul_assoc]

def Pair (n : ℕ) (x y : B) := ∀ i j : ℕ, n < i+j → x^i * y^j = 0
variable {r}
lemma Pair.l (h : Pair n x y) : x^(n+1) = 0 := by simpa using h (n+1) 0 (by omega)
lemma Pair.right (h : Pair n x y) : y^(n+1) = 0 := by simpa using h 0 (n+1) (by omega)
variable (r)
lemma ec₂ (h : Pair n x y) (f : FPS A) (hf : F 0 0 = 0) :
    ev₂ r n (fpsComp2 f F) x y = ev r n f (ev₂ r n F x y) := by
  change _ = ∑ k ∈ range (n+1), r (f k) * ev₂ r n F x y ^ k
  simp_rw [← e₂pow r h.l h.right]
  simp only [ev₂, ev, mul_sum, sum_mul, ← mul_assoc]
  conv_rhs => rw [sum_comm]; arg 2; ext i; rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i+j ≤ n
  · have e : fpsComp2 f F i j = ∑ k ∈ range (n+1), f k * fps2Pow F k i j :=
      (sr _ _).trans (extend hij _ (by intro k hk; simp [high₂ hf hk]))
    simp [e, map_sum, sum_mul]
  · simp [mul_assoc, mul_comm (y^j) (x^i), h i j (by omega)]

lemma pre (hx : x^(n+1) = 0) (hy : y^(n+1) = 0) (F : FPS2 A)
    (hf : f 0 = 0) (hg : g 0 = 0) :
    ev₂ r n (fps2PreComp F f g) x y = ev₂ r n F (ev r n f x) (ev r n g y) := by
  unfold ev₂
  have row (a : ℕ) : ev r n (F a) (ev r n g y) =
      ∑ b ∈ range (n+1), r (F a b) * ev r n (fpsPow g b) y := by
    simp_rw [epow r hy]; rfl
  simp_rw [row, ← epow r hx]
  have e (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
      fps2PreComp F f g i j = ∑ a ∈ range (n+1), ∑ b ∈ range (n+1),
        F a b * fpsPow f a i * fpsPow g b j := by
    simp only [fps2PreComp, sr]
    rw [extend hi _ (by intro a ha; simp [high hf ha])]
    exact sum_congr rfl fun a _ => extend hj _ (by intro b hb; simp [high hg hb])
  conv_rhs =>
    arg 2; ext a; arg 2; rw [ev]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  simp only [ev, mul_sum, sum_mul]
  conv_rhs => arg 2; ext a; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [e i j (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))]
  simp only [map_sum, map_mul, sum_mul]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

lemma diag (hx : x^(n+1) = 0) (F : FPS2 A) (hf : f 0 = 0) (hg : g 0 = 0) :
    ev r n (fps2Diag F f g) x = ev₂ r n F (ev r n f x) (ev r n g x) := by
  have e (k : ℕ) (hk : k ≤ n) (hf : f 0 = 0) (hg : g 0 = 0) :
      fps2Diag F f g k = ∑ a ∈ range (n+1), ∑ b ∈ range (n+1),
        F a b * fpsMul (fpsPow f a) (fpsPow g b) k := by
    have z (a b : ℕ) (h : k < a ∨ k < b) : fpsMul (fpsPow f a) (fpsPow g b) k = 0 := by
      rw [fpsMul, sr]
      apply sum_eq_zero
      intro i hi
      simp only [mem_range] at hi
      rcases h with h | h
      · rw [high hf (by omega), zero_mul]
      · rw [high hg (by omega), mul_zero]
    simp only [fps2Diag, sr]
    rw [extend hk _ (by intro a ha; simp [z a _ (.inl ha)])]
    exact sum_congr rfl fun a _ => extend hk _ (by intro b hb; simp [z a b (.inr hb)])
  have row (a : ℕ) : ev r n (F a) (ev r n g x) * ev r n f x ^ a =
      ∑ b ∈ range (n+1), r (F a b) * ev r n (fpsMul (fpsPow f a) (fpsPow g b)) x := by
    simp_rw [emul r hx, epow r hx]
    conv_lhs => arg 1; rw [ev]
    rw [sum_mul]
    exact sum_congr rfl fun b _ => by ring
  unfold ev₂
  simp_rw [row]
  simp only [ev, mul_sum]
  conv_rhs => arg 2; ext a; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  simp [e k (Nat.le_of_lt_succ (mem_range.mp hk)) hf hg, map_sum, sum_mul, mul_assoc]

section Test
open PowerSeries
abbrev D (A : Type) [CommRing A] := PowerSeries (PowerSeries A)
def cut (A : Type) [CommRing A] (n : ℕ) : Ideal (D A) where
  carrier := {p | ∀ i j : ℕ, i+j ≤ n → coeff j (coeff i p) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq i j hij
    simp [hp i j hij, hq i j hij]
  smul_mem' := by
    intro p q hq i j hij
    rw [smul_eq_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum]
    apply sum_eq_zero
    intro a ha
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_eq_zero
    intro b hb
    rw [hq (i-a) (j-b) (by omega), mul_zero]

lemma detect (F G : FPS2 A) (i j : ℕ) (n : ℕ) (hij : i+j ≤ n)
    (h : ∀ (B : Type) [CommRing B] (r : A →+* B) (x y : B), Pair n x y →
      ev₂ r n F x y = ev₂ r n G x y) : F i j = G i j := by
  let s : A →+* D A := C.comp C
  let x : D A := X
  let y : D A := C X
  let p := Ideal.Quotient.mk (cut A n)
  have hp : Pair n (p x) (p y) := by
    intro a b hab
    rw [← map_pow, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    intro u v huv
    dsimp [x,y]
    rw [← map_pow, coeff_mul_C, coeff_X_pow]
    by_cases e : u = a
    · simp [e, coeff_X_pow, show v ≠ b by omega]
    · simp [e]
  have lift (H : FPS2 A) :
      ev₂ (p.comp s) n H (p x) (p y) = p (ev₂ s n H x y) := by
    simp [ev₂, ev, map_sum]
  have readc (H : FPS2 A) : coeff j (coeff i (ev₂ s n H x y)) = H i j := by
    have row (a : ℕ) : ev s n (H a) y = C (∑ b ∈ range (n+1), C (H a b) * X^b) := by
      simp [ev, s, y, map_sum]
    unfold ev₂
    simp_rw [row]
    have c (a : ℕ) (z : PowerSeries A) :
        coeff i (C z * x^a) = if i = a then z else 0 := by
      rw [coeff_C_mul, show x = X from rfl, coeff_X_pow]
      simp [mul_ite]
    rw [map_sum]
    simp_rw [c]
    simp [show i < n+1 by omega, show j < n+1 by omega, map_sum, coeff_C_mul,
      coeff_X_pow, mul_ite]
  have e := h _ (p.comp s) _ _ hp
  rw [lift, lift, Ideal.Quotient.eq] at e
  have t := e i j hij
  simpa only [map_sub, readc, sub_eq_zero] using t

end Test

lemma ext₂ (F G : FPS2 A)
    (h : ∀ (B : Type) [CommRing B] (r : A →+* B) (n : ℕ) (x y : B), Pair n x y →
      ev₂ r n F x y = ev₂ r n G x y) : F = G := by
  funext i j
  exact detect F G i j (i+j) le_rfl fun B _ r => h B r (i+j)

lemma ext₁ (f g : FPS A)
    (h : ∀ (B : Type) [CommRing B] (r : A →+* B) (n : ℕ) (x : B), x^(n+1) = 0 →
      ev r n f x = ev r n g x) : f = g := by
  let u := fun (f : FPS A) (i j : ℕ) => if i = 0 then f j else 0
  have e : u f = u g := by
    apply ext₂
    intro B _ r n x y hp
    have t (a : FPS A) : ev₂ r n (u a) x y = ev r n a y := by
      unfold ev₂
      rw [sum_eq_single_of_mem 0 (by simp)]
      · simp [u]
      · intro i _ hi
        simp [ev, u, hi]
    rw [t, t, h B r n y hp.right]
  exact funext fun j => by simpa [u] using congrFun (congrFun e 0) j

variable {π : A} {q : ℕ}
lemma bin (n k : ℕ) : binom n k = n.choose k := by
  induction n generalizing k <;> cases k <;> simp [binom, Nat.choose, *]

lemma fresh (H : IsLubinTateRing π q) (hr : r π = 0) (x y : B) :
    (x+y)^q = x^q + y^q := by
  have hq := H.1
  rw [add_pow, sum_range_succ, sum_eq_single_of_mem 0 (by simp; omega)]
  · simp [add_comm]
  · intro k hk he
    obtain ⟨t, ht⟩ := H.2.2.2.1 k (by omega) (mem_range.mp hk)
    rw [bin] at ht
    have e := congrArg r ht
    simp [hr] at e
    rw [e, mul_zero]

lemma freshSum (H : IsLubinTateRing π q) (hr : r π = 0) (m : ℕ) (u : ℕ → B) :
    (∑ i ∈ range m, u i)^q = ∑ i ∈ range m, u i ^ q := by
  induction m with
  | zero => simp [zero_pow (show q ≠ 0 from by have := H.1; omega)]
  | succ m ih => rw [sum_range_succ, fresh r H hr, ih, sum_range_succ]

lemma frob (hf : IsLubinTateSeries π q f) (hr : r π = 0) (hx : x^(n+1) = 0) :
    ev r n f x = x^q := by
  have e (i : ℕ) : r (f i) = if i = q then 1 else 0 := by
    obtain ⟨t, ht⟩ := hf.2.2 i
    have z := congrArg r ht
    simpa [hr, apply_ite r, sub_eq_zero] using z
  by_cases h : q < n+1
  · simp [ev, e, ite_mul, h]
  · simp [ev, e, ite_mul, h, pow_eq_zero_of_le (by omega : n+1 ≤ q) hx]

lemma nil₂ (hp : Pair n x y) (hf : F 0 0 = 0) : ev₂ r n F x y ^ (n+1) = 0 := by
  rw [← e₂pow r hp.l hp.right, ev₂]
  apply sum_eq_zero
  intro i _
  rw [ev, sum_mul]
  apply sum_eq_zero
  intro j _
  by_cases h : i+j ≤ n
  · simp [high₂ hf (show i+j < n+1 by omega)]
  · rw [mul_assoc, mul_comm (y^j), hp i j (by omega), mul_zero]

def err (f g : FPS A) (F : FPS2 A) (i j : ℕ) :=
  fpsComp2 f F i j - fps2PreComp F g g i j

lemma divisible (H : IsLubinTateRing π q) (hf : IsLubinTateSeries π q f)
    (hg : IsLubinTateSeries π q g) (hF : F 0 0 = 0) (i j : ℕ) :
    π ∣ err f g F i j := by
  let I := Ideal.span ({π} : Set A)
  let p := Ideal.Quotient.mk I
  have z : p π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have eq : (fun a b => p (fpsComp2 f F a b)) =
      (fun a b => p (fps2PreComp F g g a b)) := by
    apply ext₂
    intro B _ s n x y hp
    let t := s.comp p
    have ht : t π = 0 := by simp [t,z]
    change ev₂ t n (fpsComp2 f F) x y = ev₂ t n (fps2PreComp F g g) x y
    rw [ec₂ t hp f hF, pre t hp.l hp.right F hg.1 hg.1,
      frob t hf ht (nil₂ t hp hF), frob t hg ht hp.l, frob t hg ht hp.right]
    have fixc (a : A) : t a ^ q = t a := by
      obtain ⟨u, hu⟩ := H.2.2.2.2 a
      simpa [ht, sub_eq_zero] using congrArg t hu
    simp only [ev₂, ev, freshSum t H ht, mul_pow, fixc, ← pow_mul, mul_comm q]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp
    (congrFun (congrFun eq i) j))

lemma pow1 (F : FPS2 A) (i j : ℕ) : fps2Pow F 1 i j = F i j := by
  simp [fps2Pow, fps2Mul, fps2One, sr, ite_and, ite_mul]

lemma lead (hg : g 0 = 0) (i : ℕ) : fpsPow g i i = g 1 ^ i := by
  induction i with
  | zero => simp [fpsPow, fpsOne]
  | succ i ih =>
    rw [fpsPow, fpsMul, sr, sum_range_succ, sum_range_succ]
    have z : ∑ a ∈ range i, fpsPow g i a * g (i+1-a) = 0 :=
      sum_eq_zero fun a ha => by rw [high hg (mem_range.mp ha), zero_mul]
    simp [z, ih, hg, pow_succ]

variable {G : FPS2 A}
lemma stable (hF : F 0 0 = 0) (hG : G 0 0 = 0)
    (h : ∀ a b, a+b < n → F a b = G a b)
    (i j k : ℕ) (hij : i+j ≤ n) (hk : k ≠ 1 ∨ i+j < n) :
    fps2Pow F k i j = fps2Pow G k i j := by
  induction k generalizing i j with
  | zero => rfl
  | succ k ih =>
    simp only [fps2Pow, fps2Mul, sr]
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    simp only [mem_range] at ha hb
    by_cases e : a+b = i+j
    · simp [show i-a = 0 by omega, show j-b = 0 by omega, hF,hG]
    rw [ih a b (by omega) (.inr (by omega))]
    by_cases l : i-a+(j-b) < n
    · rw [h _ _ l]
    · rw [high₂ hG (show a+b < k by omega), zero_mul, zero_mul]

lemma delta (hf : IsLubinTateSeries π q f) (hg : IsLubinTateSeries π q g)
    (hF : F 0 0 = 0) (hG : G 0 0 = 0)
    (i j : ℕ) (hn : 1 ≤ i+j) (h : ∀ a b, a+b < i+j → F a b = G a b) :
    err f g F i j - err f g G i j =
      (π - π^(i+j)) * (F i j - G i j) := by
  have l : fpsComp2 f F i j - fpsComp2 f G i j = π * (F i j - G i j) := by
    simp only [fpsComp2, sr, ← sum_sub_distrib]
    rw [sum_eq_single_of_mem 1 (by simp; omega)]
    · rw [pow1, pow1, hf.2.1, mul_sub]
    · intro k _ hk
      rw [stable hF hG h i j k le_rfl (.inl hk), sub_self]
  have u : fps2PreComp F g g i j - fps2PreComp G g g i j =
      π^(i+j) * (F i j - G i j) := by
    simp only [fps2PreComp, sr, ← sum_sub_distrib]
    rw [sum_eq_single_of_mem i (by simp)]
    · rw [sum_eq_single_of_mem j (by simp)]
      · rw [lead hg.1, lead hg.1, hg.2.1, pow_add]
        ring
      · intro b hb he
        simp only [mem_range] at hb
        rw [h i b (by omega), sub_self]
    · intro a ha he
      simp only [mem_range] at ha
      apply sum_eq_zero
      intro b hb
      simp only [mem_range] at hb
      rw [h a b (by omega), sub_self]
  unfold err
  linear_combination l - u

lemma low (hf : f 0 = 0) (hg : g 0 = 0) (he : f 1 = g 1)
    (hF : F 0 0 = 0) (i j : ℕ) (h : i+j ≤ 1) : err f g F i j = 0 := by
  have : i = 0 ∧ j = 0 ∨ i = 1 ∧ j = 0 ∨ i = 0 ∧ j = 1 := by omega
  rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [err, fpsComp2, fps2PreComp, sumRange, fpsPow, fpsOne, fpsMul,
      fps2Pow, fps2One, fps2Mul, hf,hg,he,hF, mul_comm]

lemma cancel (H : IsLubinTateRing π q) (hn : 2 ≤ n) (a : A)
    (h : (π - π^n) * a = 0) : a = 0 := by
  obtain ⟨u, hu⟩ := H.2.2.1 (n-1) (by omega)
  have e : π^n = π^(n-1)*π := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [e] at h
  apply H.2.1
  linear_combination -u * h - π*a * hu

lemma unique (H : IsLubinTateRing π q) (hf : IsLubinTateSeries π q f)
    (hg : IsLubinTateSeries π q g) (hF : F 0 0 = 0) (hG : G 0 0 = 0)
    (l : F 1 0 = G 1 0) (u : F 0 1 = G 0 1)
    (e : fpsComp2 f F = fps2PreComp F g g) (d : fpsComp2 f G = fps2PreComp G g g) :
    F = G := by
  funext i j
  induction hn : i+j using Nat.strong_induction_on generalizing i j with
  | h n ih =>
    by_cases k : 2 ≤ i+j
    · apply sub_eq_zero.mp
      apply cancel H k
      rw [← delta hf hg hF hG i j (by omega) (fun a b hab => ih (a+b) (by omega) a b rfl)]
      simp [err, e, d]
    · have : i = 0 ∧ j = 0 ∨ i = 1 ∧ j = 0 ∨ i = 0 ∧ j = 1 := by omega
      rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hF.trans hG.symm
      · exact l
      · exact u

noncomputable def build (π : A) (f g : FPS A) (l u : A) (i j : ℕ) : A :=
  if i+j < 2 then (if i = 1 then l else if j = 1 then u else 0)
  else
    let P := fun a b => if _h : a+b < i+j then build π f g l u a b else 0
    open Classical in
    if h : ∃ t, err f g P i j = (π^(i+j) - π) * t then h.choose else 0
termination_by i+j

lemma exists₂ (H : IsLubinTateRing π q) (hf : IsLubinTateSeries π q f)
    (hg : IsLubinTateSeries π q g) (l u : A) :
    ∃ F : FPS2 A, F 0 0 = 0 ∧ F 1 0 = l ∧ F 0 1 = u ∧
      fpsComp2 f F = fps2PreComp F g g := by
  let T := build π f g l u
  have z : T 0 0 = 0 := by unfold T; rw [build]; rfl
  refine ⟨T, z, ?_, ?_, ?_⟩
  · unfold T; rw [build]; rfl
  · unfold T; rw [build]; rfl
  funext i j
  apply sub_eq_zero.mp
  change err f g T i j = 0
  by_cases k : i+j < 2
  · exact low hf.1 hg.1 (hf.2.1.trans hg.2.1.symm) z i j (by omega)
  let P := fun a b => if _h : a+b < i+j then T a b else 0
  have pz : P 0 0 = 0 := by simp [P,z]
  obtain ⟨t, ht⟩ := divisible H hf hg pz i j
  obtain ⟨v,hv⟩ := H.2.2.1 (i+j-1) (by omega)
  have ex : ∃ w, err f g P i j = (π^(i+j) - π) * w := by
    refine ⟨v*t, ?_⟩
    rw [ht, show π^(i+j) = π^(i+j-1)*π by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    linear_combination -π*t * hv
  have val : err f g P i j = (π^(i+j) - π) * T i j := by
    conv_rhs => arg 2; unfold T; rw [build, if_neg k]
    dsimp only
    rw [dif_pos ex]
    exact ex.choose_spec
  have d := delta hf hg z pz i j (by omega) (by intro a b h; simp [P,h])
  rw [show P i j = 0 by simp [P]] at d
  linear_combination d + val

lemma exval (hx : x^(n+1) = 0) : ev r n fpsX x = x := by
  cases n with
  | zero => simp at hx; simp [ev,fpsX,hx]
  | succ n => simp [ev,fpsX,apply_ite r,ite_mul]

lemma ezval (n : ℕ) (x : B) : ev r n fpsZero x = 0 := by simp [ev,fpsZero]

lemma ez (hf : f 0 = 0) (n : ℕ) : ev r n f 0 = 0 := by
  rw [ev, sum_eq_single_of_mem 0 (by simp)]
  · simp [hf]
  · intro i _ hi
    simp [zero_pow hi]

def lift (a : FPS A) : FPS2 A := fun i j => if j = 0 then a i else 0
lemma elift (a : FPS A) (n : ℕ) (x y : B) : ev₂ r n (lift a) x y = ev r n a x := by
  simp [ev₂, ev, lift, apply_ite r, ite_mul]

lemma liftEq {a : FPS A} (ha : a 0 = 0) (hg : g 0 = 0)
    (e : fpsComp f a = fpsComp a g) :
    fpsComp2 f (lift a) = fps2PreComp (lift a) g g := by
  apply ext₂
  intro B _ s n x y hp
  rw [ec₂ s hp f (show lift a 0 0 = 0 by simp [lift,ha]), pre s hp.l hp.right _ hg hg,
    elift, elift, ← ec s hp.l f ha, e, ec s hp.l _ hg]

lemma uniq₁ (H : IsLubinTateRing π q) (hf : IsLubinTateSeries π q f)
    (hg : IsLubinTateSeries π q g) {a b : FPS A}
    (ha : a 0 = 0) (hb : b 0 = 0) (l : a 1 = b 1)
    (e : fpsComp f a = fpsComp a g) (d : fpsComp f b = fpsComp b g) : a = b := by
  have eq := unique H hf hg (F := lift a) (G := lift b)
    (by simp [lift,ha]) (by simp [lift,hb]) (by simp [lift,l]) (by simp [lift])
    (liftEq ha hg.1 e) (liftEq hb hg.1 d)
  exact funext fun i => by simpa [lift] using congrFun (congrFun eq i) 0

lemma exists₁ (H : IsLubinTateRing π q) (hf : IsLubinTateSeries π q f)
    (hg : IsLubinTateSeries π q g) (a : A) :
    ∃ h : FPS A, h 0 = 0 ∧ h 1 = a ∧ fpsComp f h = fpsComp h g ∧
      ∀ b : FPS A, b 0 = 0 → b 1 = a → fpsComp f b = fpsComp b g → b = h := by
  obtain ⟨T,z,l,_,e⟩ := exists₂ H hf hg a 0
  let h := fun i => T i 0
  have et (B : Type) [CommRing B] (s : A →+* B) (n : ℕ) (x : B) :
      ev s n h x = ev₂ s n T x 0 := by
    unfold ev₂
    have row (i : ℕ) : ev s n (T i) 0 = s (h i) := by
      rw [ev, sum_eq_single_of_mem 0 (by simp)]
      · simp [h]
      · intro j _ hj; simp [zero_pow hj]
    simp_rw [row]; rfl
  have d : fpsComp f h = fpsComp h g := by
    apply ext₁
    intro B _ s n x hx
    have hp : Pair n x 0 := by
      intro i j hij
      by_cases hj : j = 0
      · rw [pow_eq_zero_of_le (by omega : n+1 ≤ i) hx, zero_mul]
      · simp [zero_pow hj]
    rw [ec s hx f (show h 0 = 0 from z), ec s hx h hg.1, et, et, ← ec₂ s hp f z,
      e, pre s hx hp.right T hg.1 hg.1, ez s hg.1]
  exact ⟨h,z,l,d,fun b hb lb db => uniq₁ H hf hg hb z (lb.trans l.symm) db d⟩

lemma transComp {a b c u v : FPS A} (hz : b 0 = 0) (hc : c 0 = 0)
    (hu : u 0 = 0) (hv : v 0 = 0)
    (e : fpsComp a u = fpsComp u b) (d : fpsComp b v = fpsComp v c) :
    fpsComp a (fpsComp u v) = fpsComp (fpsComp u v) c := by
  apply ext₁
  intro B _ s n x hx
  have z : fpsComp u v 0 = 0 := by simp [fpsComp,sumRange,hu]
  rw [ec s hx a z, ec s hx u hv, ← ec s (enil s hx hv) a hu, e,
    ec s (enil s hx hv) u hz, ← ec s hx b hv, d, ec s hx v hc,
    ec s hx _ hc, ec s (enil s hx hc) u hv]

lemma idEq (f : FPS A) (hf : f 0 = 0) : fpsComp f fpsX = fpsComp fpsX f := by
  apply ext₁
  intro B _ s n x hx
  rw [ec s hx f (show (fpsX : FPS A) 0 = 0 from rfl), exval s hx, ec s hx _ hf,
    exval s (enil s hx hf)]

lemma zeroEq (f : FPS A) (hf : f 0 = 0) :
    fpsComp f fpsZero = fpsComp fpsZero f := by
  apply ext₁
  intro B _ s n x hx
  rw [ec s hx f (show (fpsZero : FPS A) 0 = 0 from rfl), ezval, ez s hf, ec s hx _ hf, ezval]

lemma c0 (f g : FPS A) : fpsComp f g 0 = f 0 := by
  simp [fpsComp,sumRange,fpsPow,fpsOne]

lemma c1 (f g : FPS A) : fpsComp f g 1 = f 1 * g 1 := by
  simp [fpsComp,sumRange,fpsPow,fpsOne,fpsMul]

lemma dv (n : ℕ) (w : B) (hf : f 0 = 0) : w ∣ ev r n f w := by
  apply dvd_sum
  intro i _
  by_cases h : i = 0
  · simp [h,hf]
  · exact dvd_mul_of_dvd_right (dvd_pow_self _ h) _

lemma pairEv (hp : Pair n x y) (hf : f 0 = 0) : Pair n (ev r n f x) (ev r n f y) := by
  intro i j hij
  obtain ⟨a,ha⟩ := dv r n x hf
  obtain ⟨b,hb⟩ := dv r n y hf
  rw [ha,hb,mul_pow,mul_pow,mul_mul_mul_comm,hp i j hij,zero_mul]

lemma swapEq (hf : f 0 = 0) (z : F 0 0 = 0)
    (e : fpsComp2 f F = fps2PreComp F f f) :
    fpsComp2 f (flip F) = fps2PreComp (flip F) f f := by
  apply ext₂
  intro B _ s n x y hp
  have sw (a b : B) : ev₂ s n (flip F) a b = ev₂ s n F b a := by
    simp only [ev₂, ev, flip, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hp' : Pair n y x := fun i j h => by rw [mul_comm, hp j i (by omega)]
  rw [ec₂ s hp f (show flip F 0 0 = 0 from z), pre s hp.l hp.right _ hf hf, sw, sw,
    ← ec₂ s hp' f z, e, pre s hp.right hp.l _ hf hf]

lemma action (H : IsLubinTateRing π q) (hf : IsLubinTateSeries π q f)
    (z : F 0 0 = 0) (e : fpsComp2 f F = fps2PreComp F f f)
    {a : FPS A} (ha : a 0 = 0) (d : fpsComp f a = fpsComp a f) :
    fpsComp2 a F = fps2PreComp F a a := by
  have zl : fpsComp2 a F 0 0 = 0 := by simp [fpsComp2,sumRange,ha]
  have zr : fps2PreComp F a a 0 0 = 0 := by simp [fps2PreComp,sumRange,z]
  apply unique H hf hf zl zr
  · simp [fpsComp2, fps2PreComp, sumRange, fpsPow, fpsOne, fpsMul, pow1, ha,z,mul_comm]
  · simp [fpsComp2, fps2PreComp, sumRange, fpsPow, fpsOne, fpsMul, pow1, ha,z,mul_comm]
  · apply ext₂
    intro B _ s n x y hp
    have hn := nil₂ s hp z
    rw [ec₂ s hp f zl, ec₂ s hp a z, ← ec s hn f ha, d, ec s hn a hf.1,
      ← ec₂ s hp f z, e, pre s hp.l hp.right F hf.1 hf.1,
      pre s hp.l hp.right _ hf.1 hf.1, ec₂ s (pairEv s hp hf.1) a z]
  · apply ext₂
    intro B _ s n x y hp
    have p := pairEv s hp ha
    rw [ec₂ s hp f zr, pre s hp.l hp.right F ha ha, ← ec₂ s p f z, e,
      pre s p.l p.right F hf.1 hf.1, ← ec s hp.l f ha, ← ec s hp.right f ha, d,
      ec s hp.l a hf.1, ec s hp.right a hf.1, pre s hp.l hp.right _ hf.1 hf.1,
      pre s (enil s hp.l hf.1) (enil s hp.right hf.1) F ha ha]

lemma pairDiag (hx : x^(n+1) = 0) (hf : f 0 = 0) (hg : g 0 = 0) :
    Pair n (ev r n f x) (ev r n g x) := by
  intro i j hij
  obtain ⟨a,ha⟩ := dv r n x hf
  obtain ⟨b,hb⟩ := dv r n x hg
  rw [ha,hb,mul_pow,mul_pow,mul_mul_mul_comm,← pow_add,
    pow_eq_zero_of_le (by omega : n+1 ≤ i+j) hx,zero_mul]

lemma addEq (H : IsLubinTateRing π q) (hf : IsLubinTateSeries π q f)
    (z : F 0 0 = 0) (l : F 1 0 = 1) (u : F 0 1 = 1)
    (e : fpsComp2 f F = fps2PreComp F f f)
    {a b c : FPS A} (ha : a 0 = 0) (hb : b 0 = 0) (hc : c 0 = 0)
    (da : fpsComp f a = fpsComp a f) (db : fpsComp f b = fpsComp b f)
    (dc : fpsComp f c = fpsComp c f) (lc : a 1 + b 1 = c 1) :
    fps2Diag F a b = c := by
  have zd : fps2Diag F a b 0 = 0 := by simp [fps2Diag,sumRange,z]
  refine uniq₁ H hf hf zd hc ?_ ?_ dc
  · simpa [fps2Diag,sumRange,fpsMul,fpsPow,fpsOne,ha,hb,l,u,add_comm] using lc
  apply ext₁
  intro B _ s n x hx
  have p := pairDiag s hx ha hb
  rw [ec s hx f zd, diag s hx F ha hb, ← ec₂ s p f z, e, pre s p.l p.right F hf.1 hf.1,
    ← ec s hx f ha, ← ec s hx f hb, da, db, ec s hx a hf.1, ec s hx b hf.1,
    ec s hx _ hf.1, diag s (enil s hx hf.1) F ha hb]

lemma canonical (H : IsLubinTateRing π q) :
    IsLubinTateSeries π q (canonicalLT π q) ∧
    ∀ n : ℕ, fpsIter (canonicalLT π q) n 0 = 0 ∧ fpsIter (canonicalLT π q) n 1 = π^n := by
  have hq := H.1
  have hf : IsLubinTateSeries π q (canonicalLT π q) := by
    refine ⟨by simp [canonicalLT, show 0 ≠ q by omega], by simp [canonicalLT], ?_⟩
    intro k
    by_cases h : k = 1
    · exact ⟨1,by simp [h,canonicalLT,show 1 ≠ q by omega]⟩
    · exact ⟨0,by simp [canonicalLT,h]⟩
  refine ⟨hf,fun n => ?_⟩
  induction n with
  | zero => simp [fpsIter,fpsX]
  | succ n ih => simp [fpsIter,c0,c1,hf.1,hf.2.1,ih.2,pow_succ']

end LT

open LT

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_328341.main := by
  constructor
  · intro A _ π q H
    refine ⟨fun f g hf hg => exists₁ H hf hg, ?_, ?_, canonical H⟩
    · intro f g hf hg
      obtain ⟨a,za,la,da,_⟩ := exists₁ H hg hf 1
      obtain ⟨b,zb,lb,db,_⟩ := exists₁ H hf hg 1
      refine ⟨a,b,za,la,zb,lb,da,db,?_,?_⟩
      · exact uniq₁ H hg hg (by rw [c0,za]) rfl (by simp [c1,la,lb,fpsX])
          (transComp hf.1 hg.1 za zb da db) (idEq g hg.1)
      · exact uniq₁ H hf hf (by rw [c0,zb]) rfl (by simp [c1,la,lb,fpsX])
          (transComp hg.1 hf.1 zb za db da) (idEq f hf.1)
    · intro f hf
      choose E he using exists₁ H hf hf
      obtain ⟨F,z,l,u,e⟩ := exists₂ H hf hf 1 1
      have ez (a : A) := (he a).1
      have el (a : A) := (he a).2.1
      have ed (a : A) := (he a).2.2.1
      have e0 : E 0 = fpsZero := ((he 0).2.2.2 _ rfl rfl (zeroEq f hf.1)).symm
      have e1 : E 1 = fpsX := ((he 1).2.2.2 _ rfl rfl (idEq f hf.1)).symm
      have m (a b : A) : E (a*b) = fpsComp (E a) (E b) :=
        ((he _).2.2.2 _ (by rw [c0,ez]) (by rw [c1,el,el])
          (transComp hf.1 hf.1 (ez a) (ez b) (ed a) (ed b))).symm
      have add (a b : A) : fps2Diag F (E a) (E b) = E (a+b) :=
        addEq H hf z l u e (ez a) (ez b) (ez _) (ed a) (ed b) (ed _) (by rw [el,el,el])
      refine ⟨E,F,fun a => ⟨ez a,el a,ed a⟩,e0,e1,
        ((he π).2.2.2 f hf.1 hf.2.1 rfl).symm,m,?_,z,l,u,e,?_,?_,?_,?_,
        fun a => action H hf z e (ez a) (ed a),add,?_⟩
      · intro a b; rw [← m, ← m, mul_comm]
      · intro G zg lg ug eg
        exact LT.unique H hf hf zg z (lg.trans l.symm) (ug.trans u.symm) eg e
      · intro i j
        have h : F = flip F := LT.unique H hf hf z z (l.trans u.symm) (u.trans l.symm)
          e (swapEq hf.1 z e)
        exact congrFun (congrFun h i) j
      · rw [← e1, ← e0, add, add_zero]
      · rw [← e1, ← e0, add, zero_add]
      · rw [← e1, add, add_neg_cancel, e0]
  · intro A L _ _ π n s gen one mul plus cyc ann σ τ hs ht inv _
    obtain ⟨u,hu⟩ := cyc (σ gen)
    have scalar (x : L) : σ x = s u x := by
      obtain ⟨a,rfl⟩ := cyc x
      rw [hs, hu, ← mul, ← mul, mul_comm]
    refine ⟨⟨u,scalar,?_⟩,fun x => by rw [scalar, scalar, ht]⟩
    obtain ⟨ρ,hρ⟩ := inv
    obtain ⟨v,hv⟩ := cyc (ρ gen)
    refine ⟨v, (ann _).mp ?_⟩
    have h := (hρ gen).1
    rw [hv,scalar,← mul] at h
    apply add_right_cancel (b := s 1 gen)
    rw [← plus, sub_add_cancel, h, zero_add, one]
