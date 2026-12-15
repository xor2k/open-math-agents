import OMAStatements.S_mo_328197
import Mathlib

open OMA.S_mo_328197
namespace Classification

variable {F : OMA.S_mo_328197.OrderedField} {D : HypertoricDatum4 F}

lemma isum {n : ℕ} (f : Fin n → ℤ) : finSumInt f = ∑ i, f i := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih => rw [finSumInt, ih, Fin.sum_univ_castSucc]; rfl

lemma mz (a : F.Carrier) : F.mul F.zero a = F.zero := by
  have e := F.left_distrib a F.zero F.zero
  rw [F.zero_add] at e
  have h := congrArg (fun x => F.add x (F.neg (F.mul a F.zero))) e
  rw [F.add_neg, F.add_assoc, F.add_neg, F.add_comm, F.zero_add] at h
  rw [F.mul_comm, ← h]

lemma op (K : OMA.S_mo_328197.OrderedField) : K.lt K.zero K.one := by
  rcases K.lt_trichotomy K.zero K.one with h|h|h
  · exact h
  · exact (K.zero_ne_one h).elim
  have t := K.add_lt_add_left (K.neg K.one) _ _ h
  rw [K.add_comm _ K.one, K.add_neg, K.add_comm, K.zero_add] at t
  have s := K.mul_pos _ _ t t
  have e := K.left_distrib (K.neg K.one) K.one (K.neg K.one)
  rw [K.add_neg, K.mul_comm _ K.zero, mz, K.mul_comm _ K.one, K.one_mul] at e
  have u := congrArg (K.add K.one) e
  rw [← K.add_assoc, K.add_neg, K.zero_add, K.add_comm, K.zero_add] at u
  rwa [← u] at s

lemma np (K : OMA.S_mo_328197.OrderedField) (n : ℕ) :
    K.lt K.zero (ofNat K (n+1)) := by
  induction n with
  | zero => simpa [ofNat, K.zero_add] using op K
  | succ n ih =>
    have t := K.add_lt_add_left K.one _ _ ih
    rw [K.add_comm _ K.zero, K.zero_add, K.add_comm] at t
    exact K.lt_trans _ _ _ (op K) t

lemma root (i : Fin D.n) (hi : D.u i ≠ 0) : ∃ x, onHyperplane D i x := by
  have hn : ofInt F (D.u i) ≠ F.zero := by
    revert hi
    generalize D.u i = z
    cases z with
    | ofNat n =>
      cases n with
      | zero => exact fun h => (h rfl).elim
      | succ n =>
        intro _ e
        have h := np F n
        change ofNat F (n+1) = F.zero at e
        rw [e] at h
        exact F.lt_irrefl _ h
    | negSucc n =>
      intro _ e
      change F.neg (ofNat F (n+1)) = F.zero at e
      have t := F.add_neg (ofNat F (n+1))
      rw [e, F.add_comm, F.zero_add] at t
      have h := np F n
      rw [t] at h
      exact F.lt_irrefl _ h
  refine ⟨F.mul (F.inv (ofInt F (D.u i))) (F.neg (D.lam i)), ?_⟩
  unfold onHyperplane
  rw [← F.mul_assoc, F.mul_inv_cancel _ hn, F.one_mul, F.add_comm, F.add_neg]

def val (q : RatPair) : ℚ := q.num / (q.den : ℚ)

lemma integral (q : RatPair) : IsIntRat q ↔ ∃ z : ℤ, val q = z := by
  have h : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  unfold IsIntRat val
  apply exists_congr
  intro z
  rw [div_eq_iff h]
  norm_cast

lemma vsum {n : ℕ} (f : Fin n → RatPair) :
    val (finSumRat f) = ∑ i, val (f i) := by
  induction n with
  | zero => simp [finSumRat, val, ratZero]
  | succ n ih =>
    have ha (p q : RatPair) : val (ratAdd p q) = val p + val q := by
      have hp := p.den_pos
      have hq := q.den_pos
      simp only [val, ratAdd]
      push_cast
      field_simp
    rw [finSumRat, ha, ih, Fin.sum_univ_castSucc]
    rfl

lemma stab (S : Fin D.n → Prop) (t : Fin D.n → RatPair) :
    InStabilizer D S t ↔ (∀ j, ¬ S j → IsIntRat (t j)) ∧
      ∃ z : ℤ, ∑ i, (D.u i : ℚ) * val (t i) = z := by
  simp only [InStabilizer, integral, vsum]
  simp [val, ratMulInt, mul_div_assoc]

lemma test (hs : IsSmooth4 D) (s : Finset (Fin D.n)) (i : Fin D.n) (hi : i ∈ s)
    (hr : IsRealizable D (· ∈ s)) (d : ℕ) (hd : 1 < d)
    (z : ℤ) (hz : ∑ j ∈ s, D.u j = z * d) : False := by
  let q : RatPair := ⟨1, d, by omega⟩
  let t := fun j => if j ∈ s then q else ratZero
  have ht : InStabilizer D (· ∈ s) t := by
    apply (stab _ _).mpr
    constructor
    · intro j hj
      simp only [t, if_neg hj]
      exact ⟨0, rfl⟩
    refine ⟨z, ?_⟩
    have e : (∑ j, (D.u j : ℚ) * val (t j)) = (↑(∑ j ∈ s, D.u j) : ℚ) * val q := by
      have vz : val ratZero = 0 := by simp [val, ratZero]
      simp only [t, apply_ite val, vz]
      simp [Finset.sum_mul, mul_ite]
    rw [e, hz]
    have h : (d : ℚ) ≠ 0 := by positivity
    simp [q, val]
    field_simp
  have h := hs _ hr t ht i
  simp only [t, if_pos hi] at h
  obtain ⟨k, hk⟩ := h
  change 1 = k * (d : ℤ) at hk
  have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 1) (show (d : ℤ) ∣ 1 from
    ⟨k, hk.trans (mul_comm _ _)⟩)
  omega

lemma unitAt (hs : IsSmooth4 D) (i : Fin D.n) (x) (hx : onHyperplane D i x) :
    D.u i = 1 ∨ D.u i = -1 := by
  have a := test hs {i} i (by simp) ⟨x, by simpa using hx⟩
  by_cases h : D.u i = 0
  · exact (a 2 (by decide) 0 (by simp [h])).elim
  by_contra hn
  apply a (D.u i).natAbs (by omega) (if 0 < D.u i then 1 else -1)
  rw [Finset.sum_singleton]
  split <;> rw [Int.natCast_natAbs] <;> simp only [abs_eq_max_neg, one_mul, neg_one_mul] <;> omega

lemma criterion (D : HypertoricDatum4 F) :
    IsSmooth4 D ↔
      (∀ i, D.u i = 0 → D.lam i ≠ F.zero) ∧
      (∀ i, D.u i ≠ 0 → D.u i = 1 ∨ D.u i = -1) ∧
      (∀ i j, i ≠ j → D.u i ≠ 0 → D.u j ≠ 0 →
        ∀ x, ¬ (onHyperplane D i x ∧ onHyperplane D j x)) := by
  constructor
  · intro hs
    refine ⟨?_, ?_, ?_⟩
    · intro i h e
      have t := unitAt hs i F.zero (by
        unfold onHyperplane
        rw [h, e]
        change F.add (F.mul F.zero _) _ = _
        rw [mz, F.zero_add])
      omega
    · intro i hi
      obtain ⟨x,hx⟩ := root i hi
      exact unitAt hs i x hx
    · rintro i j hij _ _ x ⟨hi,hj⟩
      have a := test hs {i,j} i (by simp) ⟨x, by simp [hi,hj]⟩ 2 (by decide)
      apply a ((D.u i + D.u j) / 2)
      rw [Finset.sum_pair hij]
      have := unitAt hs i x hi
      have := unitAt hs j x hj
      omega
  rintro ⟨hl,hu,hd⟩ S ⟨x,hx⟩ t ht i
  obtain ⟨ho,z,hz⟩ := (stab _ _).mp ht
  by_cases hi : S i
  · have nz (j) (hj : S j) : D.u j ≠ 0 := by
      intro e
      have h := hx j hj
      unfold onHyperplane at h
      rw [e] at h
      change F.add (F.mul F.zero _) _ = _ at h
      rw [mz, F.zero_add] at h
      exact hl j e h
    let s := Finset.univ.erase i
    have he (j) (hj : j ∈ s) : ∃ k : ℤ, val (t j) = k :=
      (integral _).mp (ho j fun h => hd j i (Finset.mem_erase.mp hj).1
        (nz j h) (nz i hi) x ⟨hx j h, hx i hi⟩)
    choose! k hk using he
    let w := ∑ j ∈ s, D.u j * k j
    have hw : (w : ℚ) = ∑ j ∈ s, (D.u j : ℚ) * val (t j) := by
      unfold w
      push_cast
      exact Finset.sum_congr rfl fun j hj => by rw [hk j hj]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← hw] at hz
    apply (integral _).mpr
    rcases hu i (nz i hi) with e|e
    · refine ⟨z-w, ?_⟩
      rw [e] at hz
      push_cast at *
      linarith
    · refine ⟨w-z, ?_⟩
      rw [e] at hz
      push_cast at *
      linarith
  exact ho i hi

noncomputable abbrev ord (K : OMA.S_mo_328197.OrderedField) : LinearOrder K.Carrier := by
  classical
  exact {
    lt := K.lt
    le := fun a b => K.lt a b ∨ a = b
    le_refl := fun _ => .inr rfl
    le_trans := by
      rintro a b c (h|rfl) (g|rfl)
      · exact .inl (K.lt_trans _ _ _ h g)
      · exact .inl h
      · exact .inl g
      · exact .inr rfl
    le_antisymm := by
      rintro a b (h|rfl) (g|e)
      · exact (K.lt_irrefl _ (K.lt_trans _ _ _ h g)).elim
      all_goals first | rfl | exact e.symm
    le_total := by
      intro a b
      rcases K.lt_trichotomy a b with h|h|h
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr (.inl h)
    lt_iff_le_not_ge := by
      intro a b
      constructor
      · intro h
        refine ⟨.inl h, ?_⟩
        rintro (g|rfl)
        · exact K.lt_irrefl _ (K.lt_trans _ _ _ h g)
        exact K.lt_irrefl _ h
      · rintro ⟨h,g⟩
        exact h.resolve_right fun e => g (.inr e.symm)
    toDecidableLE := fun _ _ => Classical.propDecidable _
  }

lemma enumerate {I A : Type} [Fintype I] [Nonempty I] [LinearOrder A]
    (x : I → A) (hi : Function.Injective x) :
    ∃ (m : ℕ) (f : Fin m → I), 0 < m ∧ StrictMono (x ∘ f) ∧ Function.Bijective f := by
  let := LinearOrder.lift' x hi
  let s : Finset I := Finset.univ
  let e := s.orderIsoOfFin rfl
  refine ⟨s.card, fun j => (e j).val, Finset.card_pos.mpr Finset.univ_nonempty,
    fun _ _ h => e.strictMono h, fun _ _ h => e.injective (Subtype.ext h), ?_⟩
  intro i
  obtain ⟨j,hj⟩ := e.surjective ⟨i, Finset.mem_univ _⟩
  exact ⟨j, congrArg Subtype.val hj⟩

lemma sorted (D : HypertoricDatum4 F) (hs : IsSmooth4 D) :
    ∃ (m : ℕ) (p : Fin m → F.Carrier) (f : Fin m → Fin D.n),
      0 < m ∧ (∀ i j : Fin m, i.val < j.val → F.lt (p i) (p j)) ∧
      (∀ j, D.u (f j) ≠ 0) ∧ (∀ j, onHyperplane D (f j) (p j)) ∧
      Function.Injective f ∧ (∀ i, D.u i ≠ 0 → ∃ j, f j = i) := by
  classical
  let := ord F
  let I := {i : Fin D.n // D.u i ≠ 0}
  have ne : Nonempty I := by
    by_contra hn
    have hu (i) : D.u i = 0 := by
      by_contra h
      exact hn ⟨⟨i,h⟩⟩
    obtain ⟨v,hv⟩ := D.surj
    simp [isum, hu] at hv
  choose x hx using fun i : I => root i.val i.property
  have inj : Function.Injective x := by
    intro i j e
    apply Subtype.ext
    by_contra h
    exact (criterion D).mp hs |>.2.2 i j h i.property j.property (x j) ⟨e ▸ hx i, hx j⟩
  obtain ⟨m,f,hm,hf,hin,hsu⟩ := enumerate x inj
  refine ⟨m, x ∘ f, fun j => (f j).val, hm, fun i j h => hf (show i < j from h),
    fun j => (f j).property, fun j => hx _, fun i j h => hin (Subtype.ext h), ?_⟩
  intro i hi
  obtain ⟨j,hj⟩ := hsu ⟨i,hi⟩
  exact ⟨j, congrArg Subtype.val hj⟩

variable {m : ℕ}

def inc (p : Monomial m) (i : Fin m) : Monomial m :=
  ⟨fun k => p.a k + if k = i then 1 else 0,
   fun k => p.b k + if k = i then 1 else 0⟩

lemma extM {p q : Monomial m} (ha : ∀ i, p.a i = q.a i) (hb : ∀ i, p.b i = q.b i) :
    p = q := by
  cases p
  cases q
  exact congrArg₂ Monomial.mk (funext ha) (funext hb)

lemma unpack {p q : Monomial m} (h : MomentStep p q) :
    ∃ (r : Monomial m) (i j : Fin m), p = inc r i ∧ q = inc r j := by
  obtain ⟨i,j,r,a,b,c,d⟩ := h
  exact ⟨r,i,j,extM a b,extM c d⟩

lemma move (p : Monomial m) (i j : Fin m) : MomentEq (inc p i) (inc p j) :=
  .step ⟨i,j,p,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

lemma liftEq {p q : Monomial m} (h : MomentEq p q) (i : Fin m) :
    MomentEq (inc p i) (inc q i) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | step h =>
    obtain ⟨r,j,k,rfl,rfl⟩ := unpack h
    have e (l) : inc (inc r l) i = inc (inc r i) l := by
      apply extM <;> intro t <;> simp only [inc] <;> omega
    rw [e j, e k]
    exact move _ _ _

def shape (a b : ℕ) (t : Fin m → ℕ) : Monomial m :=
  ⟨fun i => a + t i, fun i => b + t i⟩

lemma peel (a b : ℕ) (t : Fin m → ℕ) (n : ℕ) (h : ∑ i, t i = n+1) :
    ∃ (u : Fin m → ℕ) (i : Fin m), ∑ j, u j = n ∧ shape a b t = inc (shape a b u) i := by
  have he : ∃ i, t i ≠ 0 := by
    by_contra! hz
    simp [hz] at h
  obtain ⟨i,hi⟩ := he
  let u := fun j => t j - if j = i then 1 else 0
  have e (j) : t j = u j + if j = i then 1 else 0 := by
    unfold u
    split
    · subst j; omega
    · omega
  refine ⟨u,i,?_,?_⟩
  · have g := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => e j)
    simp [Finset.sum_add_distrib, h] at g
    omega
  · apply extM <;> intro j <;> simp only [shape, inc, add_assoc, ← e]

lemma same (a b : ℕ) (n : ℕ) (t u : Fin m → ℕ)
    (ht : ∑ i, t i = n) (hu : ∑ i, u i = n) :
    MomentEq (shape a b t) (shape a b u) := by
  induction n generalizing t u with
  | zero =>
    have e : t = u := by
      simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),
        Finset.mem_univ, forall_const] at ht hu
      exact funext fun i => (ht i).trans (hu i).symm
    rw [e]
    exact .refl _
  | succ n ih =>
    obtain ⟨v,i,hv,e⟩ := peel a b t n ht
    obtain ⟨w,j,hw,g⟩ := peel a b u n hu
    rw [e,g]
    exact (liftEq (ih v w hv hw) i).trans (move _ i j)

def totals (p : Monomial m) := (∑ i, p.a i, ∑ i, p.b i)

lemma preserve {p q : Monomial m} (h : MomentEq p q) : totals p = totals q := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | step h =>
    obtain ⟨r,i,j,rfl,rfl⟩ := unpack h
    simp [totals, inc, Finset.sum_add_distrib]

lemma diff (p : Monomial m) (d : ℤ) (h : ∀ i, (p.a i : ℤ) - p.b i = d) :
    (↑(∑ i, p.a i) : ℤ) - ↑(∑ i, p.b i) = d * m := by
  push_cast
  rw [← Finset.sum_sub_distrib]
  simp [h, mul_comm]

def toK (p : {p : Monomial m // IsKInv p}) : KleinianMonomial m :=
  ⟨∑ i, p.val.a i, ∑ i, p.val.b i, by
    obtain ⟨d,h⟩ := p.property
    exact ⟨d, diff _ _ h⟩⟩

lemma extK {u v : KleinianMonomial m} (a : u.r = v.r) (b : u.s = v.s) : u = v := by
  cases u
  cases v
  congr

lemma equivK (hm : 0 < m) (p q : {p : Monomial m // IsKInv p}) :
    MomentEq p.val q.val ↔ toK p = toK q := by
  constructor
  · intro h
    exact extK (congrArg Prod.fst (preserve h)) (congrArg Prod.snd (preserve h))
  intro e
  have ha : ∑ i, p.val.a i = ∑ i, q.val.a i := congrArg KleinianMonomial.r e
  have hb : ∑ i, p.val.b i = ∑ i, q.val.b i := congrArg KleinianMonomial.s e
  obtain ⟨d,h⟩ := p.property
  obtain ⟨c,g⟩ := q.property
  have hd := diff _ _ h
  rw [ha,hb,diff _ _ g] at hd
  have ec : c = d := mul_right_cancel₀ (by omega : (m : ℤ) ≠ 0) hd
  subst c
  have sh (r : Monomial m) (hr : ∀ i, (r.a i : ℤ) - r.b i = d) :
      ∃ t, r = shape d.toNat (-d).toNat t := by
    refine ⟨fun i => min (r.a i) (r.b i), ?_⟩
    apply extM <;> intro i <;> have := hr i <;> simp only [shape] <;> omega
  obtain ⟨t,et⟩ := sh _ h
  obtain ⟨u,eu⟩ := sh _ g
  rw [et,eu] at ha ⊢
  simp only [shape, Finset.sum_add_distrib, add_right_inj] at ha
  exact same _ _ _ _ _ ha rfl

noncomputable def back (hm : 0 < m) (u : KleinianMonomial m) : {p : Monomial m // IsKInv p} :=
  let d := u.inv.choose
  ⟨shape d.toNat (-d).toNat (fun i => if i = ⟨0,hm⟩ then min u.r u.s else 0),
    d, by intro i; simp only [shape]; omega⟩

lemma sectionK (hm : 0 < m) (u : KleinianMonomial m) : toK (back hm u) = u := by
  let d := u.inv.choose
  have hd : (u.r : ℤ) - u.s = d * m := u.inv.choose_spec
  apply extK <;> simp [toK, back, shape, Finset.sum_add_distrib, ← show d = u.inv.choose from rfl]
  all_goals
    apply (Nat.cast_injective (R := ℤ))
    push_cast
    by_cases h : 0 ≤ d
    · have ht := mul_nonneg (Nat.cast_nonneg (α := ℤ) m) h
      rw [mul_comm d] at hd
      simp only [show (d.toNat : ℤ) = d by omega, show (-d).toNat = 0 by omega,
        Nat.cast_zero, mul_zero]
      omega
    · simp only [show d.toNat = 0 by omega, show ((-d).toNat : ℤ) = -d by omega,
        mul_neg, Nat.cast_zero, mul_zero]
      have ht : d * (m : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      rw [mul_comm d] at hd ht
      omega

lemma xy (hm : 0 < m) :
    MomentEq (monMul (genX m) (genY m)) (monPow (genZ m hm) m) := by
  let t (n : ℕ) := fun i : Fin m => if i = ⟨0,hm⟩ then n else 0
  have e (n : ℕ) : monPow (genZ m hm) n = shape 0 0 (t n) := by
    induction n with
    | zero => apply extM <;> simp [monPow, shape, t]
    | succ n ih =>
      rw [monPow, ih]
      apply extM <;> intro i <;> simp [monMul, shape, t, genZ] <;> split <;> simp
  rw [e]
  exact same 0 0 m (fun _ => 1) (t m) (by simp) (by simp [t])

def entry {n : ℕ} (k l : Fin n) : ℤ :=
  if k = l then -2 else if k.val + 1 = l.val ∨ l.val + 1 = k.val then 1 else 0

def edge {n : ℕ} (k : Fin n) (i : Fin (n+1)) : ℤ :=
  (if i = k.castSucc then 1 else 0) - (if i = k.succ then 1 else 0)

lemma gram {n : ℕ} (k l : Fin n) :
    entry k l = -∑ i, edge k i * edge l i := by
  simp only [edge, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [entry, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

lemma negative {n : ℕ} (v : Fin n → ℤ) (hv : ∃ k, v k ≠ 0) :
    ∑ k, ∑ l, v k * entry k l * v l < 0 := by
  let w (i : Fin (n+1)) := ∑ k, v k * edge k i
  have eq : (∑ k, ∑ l, v k * entry k l * v l) = -∑ i, w i * w i := by
    simp only [gram, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_neg_distrib]
    congr 1
    calc
      _ = ∑ k, ∑ i, ∑ l, v k * (edge k i * edge l i) * v l :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        unfold w
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
  rw [eq, neg_lt_zero]
  let s := Finset.univ.filter fun k => v k ≠ 0
  have hs : s.Nonempty := by simpa [s, Finset.Nonempty] using hv
  let k := s.min' hs
  have hk : v k ≠ 0 := (Finset.mem_filter.mp (s.min'_mem hs)).2
  have hw : w k.castSucc = v k := by
    unfold w
    rw [Finset.sum_eq_single k]
    · simp [edge, Fin.ext_iff]
    · intro l _ hl
      by_cases h : v l = 0
      · simp [h]
      have hkl : k ≤ l := s.min'_le l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      simp [edge, Fin.ext_iff, show k.val ≠ l.val by omega, show k.val ≠ l.val + 1 by omega]
    · simp
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨k.castSucc, Finset.mem_univ _,
    by rw [hw]; exact mul_self_pos.mpr hk⟩

lemma matrix (p : Fin m → F.Carrier)
    (hp : ∀ i j : Fin m, i.val < j.val → F.lt (p i) (p j)) (k l : Fin (m-1)) :
    coreInter m p k l = entry k l := by
  have inj : Function.Injective p := by
    intro i j e
    rcases lt_trichotomy i.val j.val with h|h|h
    · have a := hp i j h
      rw [e] at a
      exact (F.lt_irrefl _ a).elim
    · exact Fin.ext h
    · have a := hp j i h
      rw [e] at a
      exact (F.lt_irrefl _ a).elim
  unfold coreInter entry
  split
  · rfl
  · split_ifs <;> first | rfl | simp only [inj.eq_iff, Fin.ext_iff] at *; omega

end Classification

open Classification

theorem OMA.solution : type_of% @OMA.S_mo_328197.main := by
  refine ⟨fun _ D => criterion D, ?_, ?_, ?_⟩
  · intro F D hs
    obtain ⟨m,p,f,hm,hp,hn,hr,hi,hf⟩ := Classification.sorted D hs
    exact ⟨m,p,f,hm,hp,hn,hr,fun _ _ h => hi h,hf⟩
  · intro m hm
    refine ⟨xy hm, toK, back hm, equivK hm, fun p => (equivK hm _ _).mpr (sectionK hm _),
      sectionK hm, ?_⟩
    intro p q hpq
    apply extK <;> simp [toK, monMul, kleinianMul, Finset.sum_add_distrib]
  · intro F m p hp
    refine ⟨matrix p hp, ?_⟩
    intro v hv
    simp only [isum, matrix p hp]
    exact negative v hv
