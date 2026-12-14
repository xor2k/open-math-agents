import OMAStatements.S_mo_122420
import Mathlib

open OMA.S_mo_122420
open Finset hiding cons
namespace Kos
variable (K : FieldS)

instance : CommRing K.Carrier :=
  letI : Add K.Carrier := ⟨K.add⟩
  letI : Mul K.Carrier := ⟨K.mul⟩
  letI : Neg K.Carrier := ⟨K.neg⟩
  letI : Zero K.Carrier := ⟨K.zero⟩
  letI : One K.Carrier := ⟨K.one⟩
  CommRing.ofMinimalAxioms K.add_assoc K.zero_add
    (fun a => (K.add_comm _ _).trans (K.add_neg_cancel a))
    K.mul_assoc K.mul_comm K.one_mul K.left_distrib

lemma ks {n} (f : Fin n → K.Carrier) : kSum K f = ∑ i, f i := by
  induction n with
  | zero => simp [kSum]; rfl
  | succ n ih => rw [kSum, ih, Fin.sum_univ_castSucc]; rfl

lemma kz : K.zero = 0 := rfl
lemma ko : K.one = 1 := rfl
lemma km (a b) : K.mul a b = a * b := rfl
lemma subK (a b) : kSub K a b = a - b := rfl

variable {K} {N : ℕ → ℕ}
abbrev Co (K : FieldS) (N : ℕ → ℕ) :=
  ∀ a b, Fin (N a) → Fin (N b) → Fin (N (a+b)) → K.Carrier
abbrev F (K : FieldS) (N : ℕ → ℕ) := PosWord N → K.Carrier
open PosWord
def cut (a : ℕ) (ha : 0 < a) (x : Fin (N a)) (f : F K N) : F K N :=
  fun w => f (cons a ha x w)
def head (u : Co K N) (a : ℕ) (ha : 0 < a) (x : Fin (N a)) (f : F K N) :
    F K N
  | nil => 0
  | cons b _ y v => ∑ z, u a b x y z * f (cons (a+b) (by omega) z v)

variable (u : Co K N)
lemma step (a ha x) (f : F K N) (w : PosWord N) :
    barCoboundary K N u f (cons a ha x w) =
    head u a ha x f w - barCoboundary K N u (cut a ha x f) w := by
  cases w <;> simp [head, barCoboundary, ks, km, kz, subK]
  rfl

lemma lin (w : PosWord N) : ∃ L : F K N →ₗ[K.Carrier] K.Carrier,
    ∀ f, L f = barCoboundary K N u f w := by
  refine ⟨{ toFun := fun f => barCoboundary K N u f w
            map_add' := ?_
            map_smul' := ?_ }, fun _ => rfl⟩
  · induction w with
    | nil => simp [barCoboundary, kz]
    | cons a ha x v ih =>
      intro f g
      rw [step, step, step, show cut a ha x (f+g) = cut a ha x f + cut a ha x g from rfl, ih]
      cases v <;> simp [head, mul_add, sum_add_distrib] <;> abel
  · induction w with
    | nil => simp [barCoboundary, kz]
    | cons a ha x v ih =>
      intro c f
      rw [step, step, show cut a ha x (c • f) = c • cut a ha x f from rfl, ih]
      cases v <;> simp [head, smul_eq_mul, mul_sub, mul_sum, mul_left_comm]

noncomputable def B (u : Co K N) (w : PosWord N) := (lin u w).choose
lemma be (w : PosWord N) (f : F K N) : barCoboundary K N u f w = B u w f :=
  ((lin u w).choose_spec f).symm

variable {A : LocFinGradedAlg K} {m : ℕ} (D : FlatGradedDef K A m)
def mu (i : ℕ) : Co K A.dim := D.defCoeff ⟨min i m, by omega⟩
lemma mu_eq (i : ℕ) (h : i ≤ m) : mu D i = D.defCoeff ⟨i, by omega⟩ := by
  unfold mu
  simp [min_eq_left h]

lemma transportSum (N : ℕ → ℕ) (a b : ℕ) (h : a = b)
    (g : Fin (N b) → K.Carrier) (f : ∀ d, Fin (N d) → K.Carrier) :
    (∑ e : Fin (N a), g ⟨e.val, by rw [← h]; exact e.isLt⟩ * f a e) =
    ∑ e, g e * f b e := by subst b; rfl

set_option maxHeartbeats 800000 in
lemma triple (r : ℕ) (hr : r ≤ m) (a b c : ℕ) (x y z)
    (f : ∀ d, Fin (A.dim d) → K.Carrier) :
    (∑ i ∈ range (r+1), ∑ t, mu D i a b x y t *
      ∑ e, mu D (r-i) (a+b) c t z e * f (a+b+c) e) =
    ∑ i ∈ range (r+1), ∑ t, mu D i b c y z t *
      ∑ e, mu D (r-i) a (b+c) x t e * f (a+(b+c)) e := by
  have H (e : Fin (A.dim (a+b+c))) :
      (∑ i ∈ range (r+1), ∑ t, mu D i a b x y t * mu D (r-i) (a+b) c t z e) =
      ∑ i ∈ range (r+1), ∑ t, mu D i b c y z t *
        mu D (r-i) a (b+c) x t ⟨e.val, by rw [← Nat.add_assoc]; exact e.isLt⟩ := by
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    have h := D.assoc ⟨r, by omega⟩ a b c x y z e
    simp only [ks, km] at h
    convert h using 1 <;> apply sum_congr rfl <;> intro i hi <;>
      rw [mu_eq D _ (by omega), mu_eq D _ (by omega)]
  have h := congrArg (fun g : Fin (A.dim (a+b+c)) → K.Carrier =>
    ∑ e, g e * f (a+b+c) e) (funext H)
  rw [transportSum A.dim _ _ (Nat.add_assoc a b c)
    (fun e => ∑ i ∈ range (r+1), ∑ t, mu D i b c y z t * mu D (r-i) a (b+c) x t e) f] at h
  simp only [sum_mul, mul_assoc] at h
  rw [sum_comm, sum_comm (s := univ) (t := range (r+1))] at h
  simp only [mul_sum]
  convert h using 1 <;> apply sum_congr rfl <;> intros <;> rw [sum_comm]

lemma expand (v : Co K N) (f : F K N) (a ha x b hb y) (w : PosWord N) :
    barCoboundary K N u (barCoboundary K N v f) (cons a ha x (cons b hb y w)) =
    (∑ t, u a b x y t * head v (a+b) (by omega) t f w) -
    head u b hb y (head v a ha x f) w -
    (∑ t, u a b x y t * B v w (cut (a+b) (by omega) t f)) +
    (∑ t, v a b x y t * B u w (cut (a+b) (by omega) t f)) +
    barCoboundary K N u (barCoboundary K N v (cut a ha x f)) (cons b hb y w) := by
  have h : cut a ha x (barCoboundary K N v f) =
      head v a ha x f - barCoboundary K N v (cut a ha x f) := by
    funext l
    exact step v a ha x f l
  have g : cut b hb y (head v a ha x f) =
      ∑ t, v a b x y t • cut (a+b) (by omega) t f := by
    funext l
    simp [cut, head, Finset.sum_apply]
  rw [step, h, be u, map_sub, ← be, ← be, step u b hb y (head v a ha x f), g,
    be u w, map_sum]
  simp only [head, step v, mul_sub, sum_sub_distrib, map_smul, smul_eq_mul, be v]
  abel

set_option maxHeartbeats 800000 in
lemma diag (r : ℕ) (hr : r ≤ m) (f : F K A.dim) (w : PosWord A.dim) :
    (∑ i ∈ range (r+1), barCoboundary K A.dim (mu D i)
      (barCoboundary K A.dim (mu D (r-i)) f) w) = 0 := by
  induction w generalizing f with
  | nil => simp [barCoboundary, kz]
  | cons a ha x l ih =>
    cases l with
    | nil => simp [barCoboundary, kz]
    | cons b hb y w =>
      simp only [expand, sum_add_distrib, sum_sub_distrib, ih, add_zero]
      have h := sum_range_reflect (fun i => ∑ t, mu D i a b x y t *
        B (mu D (r-i)) w (cut (a+b) (by omega) t f)) (r+1)
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero] at h
      have hh : (∑ i ∈ range (r+1), ∑ t, mu D (r-i) a b x y t *
          B (mu D i) w (cut (a+b) (by omega) t f)) =
          ∑ i ∈ range (r+1), ∑ t, mu D i a b x y t *
          B (mu D (r-i)) w (cut (a+b) (by omega) t f) := by
        refine Eq.trans ?_ h
        apply sum_congr rfl
        intro i hi
        rw [show r-(r-i) = i by have := mem_range.mp hi; omega]
      rw [hh, sub_add_cancel, sub_eq_zero]
      cases w with
      | nil => simp [head]
      | cons c hc z s =>
        simpa only [head, dif_pos (show 0 < a+b+c by omega),
          dif_pos (show 0 < a+(b+c) by omega)] using
          triple D r hr a b c x y z (fun d e => if hd : 0 < d then f (cons d hd e s) else 0)

abbrev DF (A : LocFinGradedAlg K) (m : ℕ) := Fin (m+1) → F K A.dim
def idx (m i : ℕ) : Fin (m+1) := ⟨min i m, by omega⟩
lemma db (f : DF A m) (r : Fin (m+1)) (w) :
    defBarCoboundary K A m D f r w =
    ∑ i ∈ range (r.val+1), B (mu D i) w (f (idx m (r.val-i))) := by
  rw [← Fin.sum_univ_eq_sum_range, defBarCoboundary, ks]
  apply sum_congr rfl
  intro i hi
  rw [← be, mu_eq D _ (by omega)]
  simp [idx, min_eq_left (show r.val-i.val ≤ m by omega)]

lemma sq (f : DF A m) (r : Fin (m+1)) (w) :
    defBarCoboundary K A m D (defBarCoboundary K A m D f) r w = K.zero := by
  let G := fun i j => B (mu D i) w
    (barCoboundary K A.dim (mu D j) (f (idx m (r.val-(i+j)))))
  rw [db, kz]
  trans ∑ i ∈ range (r.val+1), ∑ j ∈ range (r.val+1-i), G i j
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    unfold G
    rw [← map_sum]
    congr 1
    funext l
    rw [db, Finset.sum_apply]
    simp only [idx, min_eq_left (show r.val-i ≤ m by omega),
      show r.val+1-i = r.val-i+1 by omega, be, Nat.sub_sub]
  rw [← sum_range_diag_flip]
  apply sum_eq_zero
  intro s hs
  have := mem_range.mp hs
  refine Eq.trans ?_ (diag D s (by omega) (f (idx m (r.val-s))) w)
  apply sum_congr rfl
  intro i hi
  unfold G
  rw [← be, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma support (p q : ℕ) (f : F K N) (hf : IsCochain K N p q f) :
    IsCochain K N (p+1) q (barCoboundary K N u f) := by
  intro w
  induction w generalizing p q f with
  | nil => simp [barCoboundary]
  | cons a ha x l ih =>
    intro h
    rw [step, kz]
    simp only [len, deg] at h
    have h1 : head u a ha x f l = 0 := by
      cases l with
      | nil => rfl
      | cons b hb y s =>
        apply sum_eq_zero
        intro z _
        rw [hf _ (by simp only [len, deg] at *; omega), kz, mul_zero]
    rw [h1, zero_sub, neg_eq_zero]
    by_cases H : p = 0 ∨ q < a
    · have h2 : cut a ha x f = 0 := by
        funext s
        exact hf _ (by simp only [len, deg]; omega)
      rw [h2, be, map_zero]
    · exact ih (p-1) (q-a) (cut a ha x f)
        (fun s hs => hf _ (by simp only [len, deg]; omega)) (by omega)

lemma lead (f : DF A m) (r : Fin (m+1)) (h : ∀ s < r, f s = 0) :
    defBarCoboundary K A m D f r = barCoboundary K A.dim A.mulCoeff (f r) := by
  funext w
  rw [db, sum_eq_single_of_mem 0 (by simp), mu_eq D 0 (by omega), D.zero_eq,
    show idx m (r.val-0) = r by apply Fin.ext; simp [idx, min_eq_left (show r.val ≤ m by omega)],
    be]
  intro i hi hn
  rw [h _ (by change min (r.val-i) m < r.val; have := mem_range.mp hi; omega), map_zero]

lemma stable (hk : IsKoszul K A) : IsDefKoszul K A m D := by
  intro p q hp hn f hf hc
  let d := defBarCoboundary K A m D
  have add (g h : DF A m) : d (g+h) = d g + d h := by
    funext r w
    simp [d, db, map_add, sum_add_distrib]
  have sub (g h : DF A m) : d (g-h) = d g - d h := by
    funext r w
    simp [d, db, map_sub, sum_sub_distrib]
  suffices H : ∀ n : ℕ, n ≤ m+1 → ∃ g : DF A m, IsDefCochain K A.dim m (p-1) q g ∧
      ∀ r : Fin (m+1), r.val < n → d g r = f r by
    obtain ⟨g,hg,e⟩ := H (m+1) le_rfl
    exact ⟨g,hg,fun r w => congrFun (e r r.isLt) w⟩
  intro n
  induction n with
  | zero => exact fun _ => ⟨0,fun _ _ _ => rfl,fun _ h => by omega⟩
  | succ n ih =>
    intro h
    obtain ⟨g,hg,e⟩ := ih (by omega)
    let r : Fin (m+1) := ⟨n,h⟩
    have H : IsCochain K A.dim p q ((f - d g) r) := by
      intro w hw
      simp only [Pi.sub_apply, hf r w hw, d, db, kz, zero_sub, neg_eq_zero]
      apply sum_eq_zero
      intro i _
      rw [← be]
      exact support _ _ _ _ (hg _) w (by rw [Nat.sub_add_cancel hp]; exact hw)
    have C := lead D (f - d g) r (fun s hs => by
      rw [Pi.sub_apply, e s hs, sub_self])
    obtain ⟨v,hv,ev⟩ := hk p q hp hn _ H (fun w => by
      rw [← C]
      change d (f-d g) r w = _
      rw [sub, Pi.sub_apply, Pi.sub_apply]
      simp only [d, hc, sq, sub_self, kz])
    let t : DF A m := fun s => if s = r then v else 0
    have ht (s) (hs : s < r) : t s = 0 := if_neg hs.ne
    refine ⟨g+t, ?_, ?_⟩
    · intro s w hw
      by_cases hs : s = r <;> simp [t, hs, hg s w hw, hg r w hw, hv w hw, kz]
    intro s hs
    rw [add, Pi.add_apply]
    rcases lt_or_eq_of_le (show s ≤ r from Nat.le_of_lt_succ hs) with l | l
    · rw [e s l, show d t s = _ from lead D t s (fun j hj => ht j (hj.trans l)), ht s l]
      funext w
      simp [be]
    · subst s
      rw [show d t r = _ from lead D t r ht, show t r = v from if_pos rfl, funext ev,
        Pi.sub_apply, add_sub_cancel]

variable (K)
def prod0 : Co K a0Dim := fun a b x y z =>
  if 0 < a ∧ 0 < b ∧ x.val = 1 ∧ y.val = z.val then 1 else 0

lemma two (a b : ℕ) (f : Fin (a0Dim (a+1+(b+1))) → K.Carrier) :
    ∑ i, f i = f ⟨0,by exact (by decide : 0 < 2)⟩ + f ⟨1,by exact (by decide : 1 < 2)⟩ :=
  Fin.sum_univ_two (fun i => f i)

def base : LocFinGradedAlg K where
  dim := a0Dim
  dim_zero := rfl
  mulCoeff := prod0 K
  assoc := by
    intro a b c x y z e
    simp only [ks, km, prod0]
    cases a <;> cases b <;> cases c <;>
      simp [two, mul_ite] <;> split_ifs <;> simp_all <;> (have he : e.val < 2 := e.isLt; omega)

def W (a : ℕ) (x : Fin 2) (w : PosWord a0Dim) : PosWord a0Dim :=
  cons (a+1) (by omega) x w

variable {K}
def hom (f : F K a0Dim) : F K a0Dim
  | nil => 0
  | cons 0 h _ _ => False.elim (by omega)
  | cons 1 _ x v => if x.val = 1 then 0 else -hom (cut 1 (by decide) x f) v
  | cons (a+2) _ x v => f (W 0 1 (W a x v))

lemma hd0 (a b : ℕ) (x y : Fin 2) (f : F K a0Dim) (w) :
    head (prod0 K) (a+1) (by omega) x f (W b y w) =
    if x.val = 1 then f (W (a+b+1) y w) else 0 := by
  unfold W
  simp only [head]
  simp only [two, prod0]
  have E (i : Fin 2) : W (a+1+b) i w = W (a+b+1) i w := by rw [Nat.succ_add]
  fin_cases y <;> simp <;> split_ifs <;> first | rfl | exact congrArg f (E 0) | exact congrArg f (E 1)

lemma hs (f : F K a0Dim) (w : PosWord a0Dim)
    (h : ∀ v : PosWord a0Dim, v.len = w.len+1 → v.deg = w.deg → f v = 0) :
    hom f w = 0 := by
  induction w generalizing f with
  | nil => rfl
  | cons a ha x v ih =>
    match a with
    | 0 => omega
    | 1 =>
      rw [hom]
      split
      · rfl
      · rw [ih, neg_zero]
        intro l hl el
        apply h <;> simp [len, deg, hl, el]
    | a+2 =>
      rw [hom]
      apply h <;> simp [W, len, deg] <;> omega

lemma contract (f : F K a0Dim)
    (hc : ∀ l, barCoboundary K a0Dim (prod0 K) f l = 0)
    (w : PosWord a0Dim) (hw : w.len ≠ w.deg) :
    barCoboundary K a0Dim (prod0 K) (hom f) w = f w := by
  induction w generalizing f with
  | nil => exact (hw rfl).elim
  | cons a ha x v ih =>
    rw [step]
    match a with
    | 0 => omega
    | 1 =>
      by_cases hx : x.val = 1
      · have ex : x = (1 : Fin 2) := Fin.ext hx
        subst x
        have E : cut 1 ha (1 : Fin 2) (hom f) = 0 := by
          funext l
          simp [cut, hom]
        rw [E, be, map_zero, sub_zero]
        cases v with
        | nil => exact (hw rfl).elim
        | cons b hb y s =>
          cases b with
          | zero => omega
          | succ b =>
            change head _ 1 _ (1 : Fin 2) _ (W b y s) = _
            erw [hd0 0 b 1 y, Nat.zero_add]
            simp [W, hom]
      · have H (g : F K a0Dim) (l) : head (prod0 K) 1 ha x g l = 0 := by
          cases l <;> simp [head, prod0, hx]
        have C (l) := hc (cons 1 ha x l)
        simp only [step, H, zero_sub, neg_eq_zero] at C
        have E : cut 1 ha x (hom f) = -hom (cut 1 ha x f) := by
          funext l
          simp [cut, hom, hx]
        rw [H, E, be, map_neg, ← be, ih _ C (by simp [len, deg] at hw; omega),
          sub_neg_eq_add, zero_add]
        rfl
    | a+2 =>
      let g := cut 1 (by decide) (1 : Fin 2) f
      have E : cut (a+2) ha x (hom f) = cut (a+1) (by omega) x g := by
        funext l
        simp [cut, hom, W, g]
      have G : head (prod0 K) (a+2) ha x (hom f) v =
          head (prod0 K) (a+1) (by omega) x g v := by
        cases v with
        | nil => rfl
        | cons b hb y s =>
          cases b with
          | zero => omega
          | succ b =>
            change head _ _ _ _ _ (W b y s) = head _ _ _ _ _ (W b y s)
            erw [hd0 (a+1) b x y, hd0 a b x y, Nat.succ_add]
            simp [W, hom, g, cut]
      erw [E, G, ← step (prod0 K) (a+1) (by omega) x g v]
      have C := hc (W 0 1 (W a x v))
      unfold W at C
      erw [step (prod0 K) 1 (by decide) (1 : Fin 2) f (W a x v)] at C
      change head _ 1 _ (1 : Fin 2) _ (W a x v) - _ = _ at C
      erw [hd0 0 a 1 x, if_pos rfl, Nat.zero_add, sub_eq_zero] at C
      exact C.symm

lemma good (K : FieldS) : IsKoszul K (base K) := by
  intro p q hp hn f hf hc
  change IsCochain K a0Dim p q f at hf
  have H : IsCochain K a0Dim (p-1) q (hom f) := by
    intro w hw
    apply hs
    intro l hl el
    exact hf l (by omega)
  refine ⟨hom f, H, fun w => ?_⟩
  change PosWord a0Dim at w
  by_cases e : w.len ≠ w.deg
  · exact contract f hc w e
  · exact (support (prod0 K) _ _ _ H w (by omega)).trans (hf w (by omega)).symm

def badProd (t : K.Carrier) : Co K atDim := fun a b x y z =>
  if a = 1 ∧ b = 1 then
    if y.val = z.val then
      if x.val = 1 then 1 else if y.val = 0 then t else 0
    else 0
  else 0

def bad (t : K.Carrier) : LocFinGradedAlg K where
  dim := atDim
  dim_zero := rfl
  mulCoeff := badProd t
  assoc := by
    intro a b c x y z e
    simp only [ks, km]
    trans (0 : K.Carrier)
    · apply sum_eq_zero
      intro i _
      unfold badProd
      split_ifs <;> first | omega | simp
    · symm
      apply sum_eq_zero
      intro i _
      unfold badProd
      split_ifs <;> first | omega | simp

lemma fails (t : K.Carrier) : ¬ IsKoszul K (bad t) := by
  intro hk
  let f : F K atDim := fun w => if w.len = 1 ∧ w.deg = 3 then 1 else 0
  have H : IsCochain K atDim 1 3 f := fun w h => if_neg (by omega)
  have C (w) : barCoboundary K atDim (badProd t) f w = 0 := by
    cases w with
    | nil => rfl
    | cons a ha x l =>
      rw [step]
      have h : IsCochain K atDim 0 (3-a) (cut a ha x f) := by
        intro v hv
        apply H
        simp only [len, deg]
        omega
      cases l with
      | nil => simp [head, barCoboundary, kz]
      | cons b hb y s =>
        have E : cut a ha x f = 0 ∨ s.len ≠ 0 ∨ b + s.deg ≠ 3-a := by
          by_cases e : a = 3
          · right; omega
          left
          funext v
          cases v <;> simp [cut, f, len, deg, e]
        have Z : barCoboundary K atDim (badProd t) (cut a ha x f) (cons b hb y s) = 0 := by
          rcases E with e | e
          · rw [e, be, map_zero]
          · exact support _ _ _ _ h _ (by simp only [len, deg]; omega)
        rw [Z, sub_zero, head]
        apply sum_eq_zero
        intro i _
        by_cases e : a = 1 ∧ b = 1
        · rw [H _ (by cases s <;> simp [len, deg, e.1, e.2]), kz, mul_zero]
        · simp [badProd, e]
  obtain ⟨g,_,hg⟩ := hk 1 3 le_rfl (by decide) f H C
  have E := hg (cons 3 (by decide) ⟨0,by exact Nat.zero_lt_one⟩ nil)
  exact K.one_ne_zero E.symm

lemma num : ¬ ∃ d : ℕ → ℕ, d 0 = 1 ∧
    hilbertAltSum atDim d 1 = 0 ∧ hilbertAltSum atDim d 2 = 0 ∧
    hilbertAltSum atDim d 3 = 0 ∧ hilbertAltSum atDim d 4 = 0 := by
  rintro ⟨d,h,a,b,c,e⟩
  norm_num [hilbertAltSum, hilbertAltSum.go, atDim, h, Int.ofNat_eq_natCast] at a b c e
  omega

variable (U : AssocAlg K)
instance : Ring U.Carrier :=
  letI : Add U.Carrier := ⟨U.add⟩
  letI : Mul U.Carrier := ⟨U.mul⟩
  letI : Neg U.Carrier := ⟨U.neg⟩
  letI : Zero U.Carrier := ⟨U.zero⟩
  letI : One U.Carrier := ⟨U.one⟩
  Ring.ofMinimalAxioms U.add_assoc U.zero_add
    (fun a => (U.add_comm _ _).trans (U.add_neg_cancel a))
    U.mul_assoc U.one_mul U.mul_one U.left_distrib U.right_distrib

lemma us {n} (f : Fin n → U.Carrier) : algSum K U f = ∑ i, f i := by
  induction n with
  | zero => simp [algSum]; rfl
  | succ n ih => rw [algSum, ih, Fin.sum_univ_castSucc]; rfl

lemma ua (x y) : U.add x y = x + y := rfl
lemma um (x y) : U.mul x y = x * y := rfl
lemma ul (a x y) : U.smul a x * y = U.smul a (x*y) := U.smul_mul_left a x y
lemma ur (a x y) : x * U.smul a y = U.smul a (x*y) := U.smul_mul_right a x y
lemma uo : U.one = 1 := rfl
lemma uz (x) : U.smul K.zero x = 0 := by
  have e : U.smul K.zero x = U.smul K.zero x + U.smul K.zero x :=
    (congrArg (fun a => U.smul a x) (K.zero_add _).symm).trans (U.add_smul _ _ _)
  exact add_left_cancel ((add_zero _).trans e).symm
lemma ud (a b x) : U.smul (kSub K a b) x = U.smul a x - U.smul b x := by
  let L : K.Carrier →+ U.Carrier :=
    ⟨⟨fun c => U.smul c x, uz U x⟩, fun _ _ => U.add_smul _ _ _⟩
  exact map_sub L a b

variable {n : ℕ} (gen : Fin n → U.Carrier)
    (T : Fin n → Fin n → Fin n → K.Carrier)

lemma assoc3 : eval3L K U gen T = eval3R K U gen T := by
  simp only [eval3L, eval3R, eval2, us, um, sum_mul, mul_sum, ul, ur, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intros
  rw [sum_comm]

lemma reduce3 (α : (Fin n → Fin n → K.Carrier) → Fin n → K.Carrier)
    (β : (Fin n → Fin n → K.Carrier) → K.Carrier)
    (P : (Fin n → Fin n → K.Carrier) → Prop)
    (H : ∀ M, P M → eval2 K U gen M = U.add (eval1 K U gen (α M)) (U.smul (β M) U.one))
    (l : ∀ k, P (fun i j => T i j k)) (r : ∀ i, P (fun j k => T i j k)) :
    U.add (eval2 K U gen (bgAlphaDiff K α T))
      (U.add (eval1 K U gen (bgBetaDiff K β T)) (U.smul K.zero U.one)) = U.zero := by
  have L (k) := H _ (l k)
  have R (i) := H _ (r i)
  have e := assoc3 U gen T
  simp only [eval3L, eval3R, L, R, eval1, us, ua, um, add_mul, mul_add,
    sum_mul, mul_sum, ul, ur, uo, one_mul, mul_one, sum_add_distrib] at e
  rw [sum_comm] at e
  simp only [eval2, eval1, bgAlphaDiff, bgBetaDiff, us, ua, um, ud, uz,
    sum_sub_distrib, add_zero]
  rw [sub_add_sub_comm, e, sub_self]
  rfl

end Kos

open Kos
theorem OMA.solution : type_of% @OMA.S_mo_122420.main := by
  refine ⟨fun K A m D => ⟨sq D, stable D⟩, ?_, ?_, ?_⟩
  · intro K
    exact ⟨base K, rfl, fun c => ⟨rfl,rfl⟩, rfl, rfl, good K, fun _ D => stable D (good K)⟩
  · intro K t _
    refine ⟨bad t, rfl, rfl, rfl, ?_, rfl, rfl, fun c => ⟨rfl,rfl⟩, fails t, num⟩
    intro c
    change badProd t 1 1 ⟨0,by decide⟩ ⟨1,by decide⟩ c = K.zero
    simp [badProd, kz]
  · intro K n R α β U gen h p T l r
    obtain ⟨a,b,c⟩ := p _ _ _ (reduce3 U gen T α β R h l r)
    exact ⟨assoc3 U gen T, a, b, (K.zero_add _).symm.trans c⟩
