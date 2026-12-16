import OMAStatements.S_mo_92307
import Mathlib

open OMA.S_mo_92307 Finset
namespace Sol
variable (k : FieldCharNe3)
local instance : Zero k.Carrier := ⟨k.zero⟩
local instance : One k.Carrier := ⟨k.one⟩
local instance : Add k.Carrier := ⟨k.add⟩
local instance : Mul k.Carrier := ⟨k.mul⟩
local instance : Neg k.Carrier := ⟨k.neg⟩
local instance : CommRing k.Carrier :=
  CommRing.ofMinimalAxioms k.add_assoc k.zero_add k.add_left_neg k.mul_assoc k.mul_comm k.one_mul k.left_distrib

lemma Z : k.zero = (0 : k.Carrier) := rfl
lemma O : k.one = (1 : k.Carrier) := rfl
lemma A : k.add = (· + ·) := rfl
lemma M : k.mul = (· * ·) := rfl
lemma N : k.neg = Neg.neg := rfl
lemma inv3 : fieldThree k * k.inv (fieldThree k) = 1 :=
  k.mul_inv_cancel _ k.three_ne_zero
lemma div3 (a : k.Carrier) : fieldThree k * (k.inv (fieldThree k) * a) = a := by
  rw [← mul_assoc, inv3, one_mul]
lemma cancel3 {a b : k.Carrier} (h : fieldThree k * a = fieldThree k * b) : a = b := by
  simpa only [← mul_assoc, mul_comm (k.inv _) (fieldThree k), inv3, one_mul] using
    congrArg (k.inv (fieldThree k) * ·) h

def tail1 (p : Poly1 k) : Poly1 k :=
  ⟨fun i => k.inv (fieldThree k) * p.val (i+2), by
    obtain ⟨n,h⟩ := p.property
    exact ⟨n, fun i hi => by simp [h _ (by omega : n < i+2), Z]⟩⟩

def tailX (p : Poly2 k) : Poly2 k :=
  ⟨fun i j => k.inv (fieldThree k) * p.val (i+2) j, by
    obtain ⟨n,m,h⟩ := p.property
    exact ⟨n,m, fun i j hij => by
      simp [h _ _ (by omega : n < i+2 ∨ m < j), Z]⟩⟩

def tailY (p : Poly2 k) : Poly2 k :=
  ⟨fun i j => k.inv (fieldThree k) * p.val i (j+2), by
    obtain ⟨n,m,h⟩ := p.property
    exact ⟨n,m, fun i j hij => by
      simp [h _ _ (by omega : n < i ∨ m < j+2), Z]⟩⟩

lemma yinj {p q : Poly2 k} (h : poly2MulThreeYSq k p = poly2MulThreeYSq k q) :
    p = q := by
  apply Subtype.ext
  funext i j
  exact cancel3 k (congrArg (fun r : Poly2 k => r.val i (j+2)) h)

lemma low (p : Poly2 k) (i j : Nat) (hi : i < 2) :
    (poly2MulThreeXSq k p).val i j = 0 := by interval_cases i <;> rfl

lemma decomp (p : Poly2 k) (h : ∀ i j, i < 2 → j < 2 → p.val i j = 0) :
    ∃ u v, p = poly2Add k (poly2MulThreeXSq k u) (poly2MulThreeYSq k v) := by
  let q := poly2Add k p (poly2Neg k (poly2MulThreeXSq k (tailX k p)))
  refine ⟨tailX k p, tailY k q, ?_⟩
  apply Subtype.ext
  funext i j
  suffices hh : q.val i j = (poly2MulThreeYSq k (tailY k q)).val i j by
    change _ = _ + (poly2MulThreeYSq k (tailY k q)).val i j
    rw [← hh]
    simp [q, poly2Add, poly2Neg, A, N, add_comm, add_left_comm]
  have hz (hj : j < 2) : q.val i j = 0 := by
    by_cases hi : i < 2
    · simp [q, poly2Add, poly2Neg, low k _ i j hi, h i j hi hj, A, N]
    · obtain ⟨m,rfl⟩ : ∃ m, i = m+2 := ⟨i-2, by omega⟩
      change p.val _ _ + -(fieldThree k * (k.inv (fieldThree k) * p.val (m+2) j)) = 0
      rw [div3, add_neg_cancel]
  match j with
  | 0 => exact hz (by decide)
  | 1 => exact hz (by decide)
  | n+2 => exact (div3 k _).symm

lemma odd (p q : Poly2 k)
    (h : poly2Add k (poly2MulThreeXSq k p) (poly2MulThreeYSq k q) = poly2Zero k) :
    ∃ r, p = poly2MulThreeYSq k r ∧ q = poly2Neg k (poly2MulThreeXSq k r) := by
  have H (i j : Nat) := congrArg (fun u : Poly2 k => u.val i j) h
  refine ⟨tailY k p, ?_, ?_⟩
  · apply Subtype.ext
    funext i j
    have hz (hj : j < 2) : p.val i j = 0 := by
      apply cancel3 k
      rw [mul_zero]
      have hh := H (i+2) j
      interval_cases j <;> exact (add_zero _).symm.trans hh
    match j with
    | 0 => exact hz (by decide)
    | 1 => exact hz (by decide)
    | n+2 => exact (div3 k _).symm
  · apply Subtype.ext
    funext i j
    have hh := H i (j+2)
    change (poly2MulThreeXSq k p).val i (j+2) + fieldThree k * q.val i j = 0 at hh
    by_cases hi : i < 2
    · rw [low k _ _ _ hi, zero_add] at hh
      change _ = -(poly2MulThreeXSq k _).val i j
      rw [low k _ _ _ hi, neg_zero]
      exact cancel3 k (by rw [mul_zero, hh])
    obtain ⟨m,rfl⟩ : ∃ m, i = m+2 := ⟨i-2, by omega⟩
    change _ = -(fieldThree k * (k.inv (fieldThree k) * p.val m (j+2)))
    rw [div3]
    change fieldThree k * p.val m (j+2) + _ = 0 at hh
    rw [← mul_add] at hh
    exact eq_neg_of_add_eq_zero_right (cancel3 k (by rw [hh, mul_zero]))

lemma rev {X Y : Type} (f : X → Y) (hf : Function.Bijective f) :
    ∃ g : Y → X, (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) :=
  ⟨(Equiv.ofBijective f hf).symm, (Equiv.ofBijective f hf).left_inv,
    (Equiv.ofBijective f hf).right_inv⟩

lemma oneH : Function.Bijective (krUnknotH0ToVec k) := by
  constructor
  · intro x y
    induction x using Quot.inductionOn with
    | _ a =>
      induction y using Quot.inductionOn with
      | _ b =>
        intro h
        let p := poly1Add k a.val (poly1Neg k b.val)
        apply Quot.sound
        refine ⟨tail1 k p, Subtype.ext ?_⟩
        funext i
        have hz (t : Fin 2) : p.val t.val = 0 := by
          have ht : a.val.val t.val = b.val.val t.val := congrFun h t
          change a.val.val t.val + -b.val.val t.val = 0
          rw [ht, add_neg_cancel] 
        match i with
        | 0 => exact hz 0
        | 1 => exact hz 1
        | n+2 => exact (div3 k (p.val (n+2))).symm
  · intro v
    let p : Poly1 k := ⟨fun i => if h : i < 2 then v ⟨i,h⟩ else k.zero,
      ⟨2, fun i hi => dif_neg (by omega)⟩⟩
    exact ⟨Quot.mk _ ⟨p,rfl⟩, funext fun i => dif_pos i.isLt⟩

lemma oneOdd (x y : MFH1 (krUnknotMF k)) : x = y := by
  have hz (a : {p : Poly1 k // poly1MulThreeXSq k p = poly1Zero k}) :
      a.val = poly1Zero k := by
    apply Subtype.ext
    funext i
    have h : fieldThree k * a.val.val i = 0 :=
      congrArg (fun p : Poly1 k => p.val (i+2)) a.property
    exact cancel3 k (h.trans (mul_zero _).symm)
  induction x using Quot.inductionOn with
  | _ a =>
    induction y using Quot.inductionOn with
    | _ b => exact congrArg (Quot.mk _) (Subtype.ext ((hz a).trans (hz b).symm))

lemma twoH : Function.Bijective (krTwoCircleH0ToVec k) := by
  constructor
  · intro x y
    induction x using Quot.inductionOn with
    | _ a =>
      induction y using Quot.inductionOn with
      | _ b =>
        intro h
        apply Quot.sound
        obtain ⟨u,v,hu⟩ := decomp k (poly2Add k a.val.1 (poly2Neg k b.val.1)) (by
          intro i j hi hj
          have ht : a.val.1.val i j = b.val.1.val i j := congrFun h (⟨i,hi⟩,⟨j,hj⟩)
          change a.val.1.val i j + -b.val.1.val i j = 0
          rw [ht, add_neg_cancel])
        refine ⟨(u,v), Prod.ext hu ?_⟩
        have he : a.val.2 = b.val.2 := yinj k (congrArg Prod.fst (a.property.trans b.property.symm))
        change poly2Add k a.val.2 (poly2Neg k b.val.2) = poly2Zero k
        rw [he]
        exact Subtype.ext (funext fun i => funext fun j => add_neg_cancel _)
  · intro v
    let p : Poly2 k := ⟨fun i j => if h : i < 2 ∧ j < 2 then v (⟨i,h.1⟩,⟨j,h.2⟩) else k.zero,
      ⟨2,2, fun i j hij => dif_neg (by omega)⟩⟩
    exact ⟨Quot.mk _ ⟨(p,poly2Zero k),(krTwoCircleMF k).d0_d1 (poly2Zero k,poly2Zero k)⟩,
      funext fun i => dif_pos (And.intro i.1.isLt i.2.isLt)⟩

lemma twoOdd (x y : MFH1 (krTwoCircleMF k)) : x = y := by
  let z : MFH1 (krTwoCircleMF k) := Quot.mk _ ⟨_,(krTwoCircleMF k).d1_d0 (poly2Zero k,poly2Zero k)⟩
  have hz (w : MFH1 (krTwoCircleMF k)) : w = z := by
    induction w using Quot.inductionOn with
    | _ a =>
      obtain ⟨r,hp,hq⟩ := odd k a.val.1 a.val.2 (congrArg Prod.fst a.property)
      apply Quot.sound
      refine ⟨(poly2Zero k,r), ?_⟩
      have hh := (krTwoCircleMF k).d0_d1 (poly2Zero k,poly2Zero k)
      change (krTwoCircleMF k).add1 a.val ((krTwoCircleMF k).neg1
        ((krTwoCircleMF k).d0 ((krTwoCircleMF k).d1 (poly2Zero k,poly2Zero k))) ) = _
      rw [hh]
      exact Eq.trans (b := a.val) (by
        apply Prod.ext <;> apply Subtype.ext <;> funext i j <;>
          simp [krTwoCircleMF, poly2Add, poly2Neg, poly2Zero, A, Z, N]) (Prod.ext hp hq)
  exact (hz x).trans (hz y).symm

lemma sum2 (f : Fin 2 → k.Carrier) : fieldFinSum k f = f 0 + f 1 :=
  congrArg (· + f 1) (zero_add (f 0))

set_option maxHeartbeats 3000000 in
lemma frobs : IsCommFrobAlg2 k (krFrobAlg k) ∧ IsCommFrobAlg2 k (khFrobAlg k) := by
  simp [IsCommFrobAlg2, Fin.forall_fin_two, sum2, krFrobAlg, khFrobAlg, Z, O, M,
    mul_comm (k.inv _) (fieldThree k), inv3]

set_option maxHeartbeats 2000000 in
lemma iso : Nonempty (FrobIso k (krFrobAlg k) (khFrobAlg k)) := by
  refine ⟨⟨fun i j => if i = j then if i = 0 then 1 else k.inv (fieldThree k) else 0,
    fun i j => if i = j then if i = 0 then 1 else fieldThree k else 0,
    ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp [Fin.forall_fin_two, sum2, krFrobAlg, khFrobAlg, Z, O, M,
      mul_assoc, mul_comm (k.inv _) (fieldThree k), inv3]

lemma diag (p : Poly2 k) :
    (fun idx : Fin 2 => (poly2Diag k p).val idx.val) =
    frobMulVec k (krFrobAlg k) (fun idx => p.val idx.1.val idx.2.val) := by
  funext i
  fin_cases i <;> simp [poly2Diag, frobMulVec, krFrobAlg, M, O, Z, fieldFinSum, A]

lemma splitP (p : Poly1 k) :
    (fun idx : Fin 2 × Fin 2 => (poly1KRSplit k p).val idx.1.val idx.2.val) =
    frobComulVec k (krFrobAlg k) (fun idx => p.val idx.val) := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [poly1KRSplit, frobComulVec, sum2, krFrobAlg, M, Z]

variable {c d : ℕ}
abbrev Mat := Fin 2 → Fin 2 → k.Carrier
abbrev Vec := Fin 2 → k.Carrier
def act (B : Mat k) (v : Vec k) : Vec k := fun i => fieldFinSum k (fun j => B i j * v j)
def pureV (v : Fin c → Vec k) : StateSpace k c := fun t => ∏ i, v i (t i)

lemma pureAct (B : Mat k) (v : Fin c → Vec k) :
    tensorPower k c B (pureV k v) = pureV k (fun i => act k B (v i)) := by
  have aux (m : ℕ) (hm : m ≤ c) :
      tensorPowerPrefix k B m hm (pureV k v) =
      pureV k (fun i => if i.val < m then act k B (v i) else v i) := by
    induction m with
    | zero => simp [tensorPowerPrefix]
    | succ m ih =>
      rw [tensorPowerPrefix, ih]
      let j : Fin c := ⟨m,hm⟩
      funext t
      let R := ∏ i ∈ univ.erase j, (if i.val < m then act k B (v i) else v i) (t i)
      have L (a : Fin 2) :
          pureV k (fun i => if i.val < m then act k B (v i) else v i)
            (fun x => if x = j then a else t x) = v j a * R := by
        unfold pureV
        rw [← mul_prod_erase _ _ (mem_univ j)]
        simp only [ite_true, show ¬ j.val < m from Nat.lt_irrefl _, if_false]
        congr 1
        apply prod_congr rfl
        intro i hi
        rw [if_neg (mem_erase.mp hi).1]
      change fieldFinSum k (fun a => k.mul (B (t j) a) _) = _
      rw [sum2]
      rw [L, L, M]
      unfold pureV
      rw [← mul_prod_erase _ _ (mem_univ j)]
      dsimp only
      rw [if_pos (show j.val < m+1 by exact Nat.lt_succ_self _)]
      have E : (∏ i ∈ univ.erase j, (if i.val < m+1 then act k B (v i) else v i) (t i)) = R := by
        apply prod_congr rfl
        intro i hi
        have hn : i.val ≠ m := fun e => (mem_erase.mp hi).1 (Fin.ext e)
        split_ifs <;> first | rfl | omega
      rw [E, act, sum2, add_mul, mul_assoc, mul_assoc]
  simpa [tensorPower, Fin.isLt] using aux c le_rfl

lemma fs {n : ℕ} (f : Fin n → k.Carrier) : fieldFinSum k f = ∑ i, f i := by
  induction n with
  | zero => simp [fieldFinSum,Z]
  | succ n ih =>
    rw [fieldFinSum, ih, Fin.sum_univ_castSucc]
    rfl

lemma combo {ι : Type} [Fintype ι] (B : Mat k) (a : ι → k.Carrier) (v : ι → StateSpace k c) :
    tensorPower k c B (fun t => ∑ i, a i * v i t) =
    fun t => ∑ i, a i * tensorPower k c B (v i) t := by
  suffices H : ∀ m (h : m ≤ c),
      tensorPowerPrefix k B m h (fun t => ∑ i, a i * v i t) =
      fun t => ∑ i, a i * tensorPowerPrefix k B m h (v i) t from H c le_rfl
  intro m h
  induction m with
  | zero => rfl
  | succ m ih =>
    funext t
    simp only [tensorPowerPrefix, ih]
    simp only [applyFactor, fs, M, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

def basisV (s : Fin c → Fin 2) : StateSpace k c := fun t => if t = s then 1 else 0
lemma expandV (v : StateSpace k c) :
    v = fun t => ∑ s, v s * basisV k s t := by
  funext t
  simp [basisV]
  rw [sum_eq_single t] <;> simp_all
  grind

def K (B : Mat k) (s t : Fin c → Fin 2) := ∏ i, B (t i) (s i)
lemma basisAct (B : Mat k) (s : Fin c → Fin 2) :
    tensorPower k c B (basisV k s) = K k B s := by
  have E : basisV k s = pureV k (fun i a => if a = s i then 1 else 0) := by
    funext t
    by_cases h : t = s
    · simp [basisV,pureV,h]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      rw [basisV, if_neg h, pureV]
      exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm
  rw [E,pureAct]
  funext t
  simp [pureV,act,fs,K]

lemma inverse (B C : Mat k)
    (h : ∀ i j, fieldFinSum k (fun a : Fin 2 => k.mul (B i a) (C a j)) =
      if i = j then k.one else k.zero) (v : StateSpace k c) :
    tensorPower k c B (tensorPower k c C v) = v := by
  have E (w : Vec k) : act k B (act k C w) = w := by
    funext i
    simp only [act, fs, mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul]
    simp only [fs,M,O,Z] at h
    simp [h]
  have H (s : Fin c → Fin 2) : tensorPower k c B (K k C s) = basisV k s := by
    have H' (u : Fin c → Vec k) :
        tensorPower k c B (tensorPower k c C (pureV k u)) = pureV k u := by
      simp only [pureAct,E]
    rw [← basisAct]
    have eq : basisV k s = pureV k (fun i a => if a = s i then 1 else 0) := by
      funext t
      by_cases ht : t = s
      · simp [basisV,pureV,ht]
      · obtain ⟨i,hi⟩ := Function.ne_iff.mp ht
        rw [basisV, if_neg ht, pureV]
        exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm
    rw [eq,H']
  rw [expandV k v, combo k C v (basisV k), combo k B v (fun s => tensorPower k c C (basisV k s))]
  simp only [basisAct,H]
  rfl

variable (e : MergeData c d)
lemma backM (s : Fin c → Fin 2) (t : Fin d → Fin 2) (a b : Fin 2) :
    mergeLift e t a b = s ↔ a = s e.i1 ∧ b = s e.i2 ∧ splitLift e s (t e.j) = t := by
  constructor
  · rintro rfl
    simp only [mergeLift, ite_true, if_neg e.hneq.symm, true_and]
    funext y
    by_cases h : y = e.j
    · simp [splitLift,h]
    · simp [splitLift,mergeLift,h,e.other_ne_i1 y h,e.other_ne_i2 y h,e.proj_other y h]
  · rintro ⟨rfl,rfl,h⟩
    funext x
    unfold mergeLift
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2]
    · obtain ⟨hu,hv⟩ := e.other_proj x h1 h2
      simpa [splitLift,hu,hv] using (congrFun h (e.proj x)).symm

lemma backS (s : Fin d → Fin 2) (t : Fin c → Fin 2) (a : Fin 2) :
    splitLift e t a = s ↔ a = s e.j ∧ mergeLift e s (t e.i1) (t e.i2) = t := by
  constructor
  · rintro rfl
    simp only [splitLift, ite_true, true_and]
    funext x
    unfold mergeLift
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2]
    · obtain ⟨hu,hv⟩ := e.other_proj x h1 h2
      simp [splitLift,hu,hv]
  · rintro ⟨rfl,h⟩
    funext y
    by_cases hy : y = e.j
    · simp [splitLift,hy]
    · simpa [splitLift,hy,mergeLift,e.other_ne_i1 y hy,e.other_ne_i2 y hy,e.proj_other y hy]
        using (congrFun h (e.other y)).symm

lemma mb (F : FrobAlg2 k) (s : Fin c → Fin 2) :
    mergeMap k F e (basisV k s) = fun t =>
      ∑ r, F.mulC (s e.i1) (s e.i2) r * basisV k (splitLift e s r) t := by
  funext t
  rw [sum_eq_single (t e.j)]
  · simp [mergeMap,fs,M,basisV,backM,ite_and]
    split_ifs <;> grind
  · intro r _ hr
    have hn : t ≠ splitLift e s r := fun h => hr (by simpa [splitLift] using (congrFun h e.j).symm)
    simp [basisV,hn]
  · simp

lemma sb (F : FrobAlg2 k) (s : Fin d → Fin 2) :
    splitMap k F e (basisV k s) = fun t =>
      ∑ r : Fin 2 × Fin 2, F.comulC (s e.j) r.1 r.2 * basisV k (mergeLift e s r.1 r.2) t := by
  funext t
  rw [sum_eq_single (t e.i1,t e.i2)]
  · simp [splitMap,fs,M,basisV,backS,ite_and]
    split_ifs <;> grind
  · rintro ⟨a,b⟩ _ hr
    have hn : t ≠ mergeLift e s a b := by
      rintro rfl
      simp [mergeLift,e.hneq.symm] at hr
    simp [basisV,hn]
  · simp

lemma factors (B : Mat k) (s : Fin c → Fin 2) (t : Fin d → Fin 2) :
    ∃ R : k.Carrier,
      (∀ a b, K k B s (mergeLift e t a b) = B a (s e.i1) * B b (s e.i2) * R) ∧
      (∀ r, K k B (splitLift e s r) t = B (t e.j) r * R) := by
  let S := (univ.erase e.i1).erase e.i2
  let T := univ.erase e.j
  refine ⟨∏ y ∈ T, B (t y) (s (e.other y)), ?_, ?_⟩
  · intro a b
    unfold K
    rw [← mul_prod_erase _ _ (mem_univ e.i1),
        ← mul_prod_erase _ _ (show e.i2 ∈ univ.erase e.i1 by simp [e.hneq.symm]), mul_assoc]
    simp only [mergeLift, ite_true, if_neg e.hneq.symm]
    congr 1
    congr 1
    have H (x) (hx : x ∈ S) := e.other_proj x (mem_erase.mp (mem_erase.mp hx).2).1 (mem_erase.mp hx).1
    apply prod_bij (fun x _ => e.proj x)
    · exact fun x hx => mem_erase.mpr ⟨(H x hx).1,mem_univ _⟩
    · intro x hx z hz he
      exact (H x hx).2.symm.trans ((congrArg e.other he).trans (H z hz).2)
    · intro y hy
      have hn := (mem_erase.mp hy).1
      exact ⟨e.other y,by simp [e.other_ne_i1 y hn,e.other_ne_i2 y hn],e.proj_other y hn⟩
    · intro x hx
      rw [if_neg (mem_erase.mp (mem_erase.mp hx).2).1,if_neg (mem_erase.mp hx).1,(H x hx).2]
  · intro r
    unfold K
    rw [← mul_prod_erase _ _ (mem_univ e.j)]
    simp only [splitLift,ite_true]
    congr 1
    apply prod_congr rfl
    intro y hy
    rw [if_neg (mem_erase.mp hy).1]

variable {F G : FrobAlg2 k} (φ : FrobIso k F G)
lemma edgeB (E : EdgeCobordism c d) (s : Fin c → Fin 2) :
    tensorPower k d φ.mat (edgeMap k F E (basisV k s)) =
      edgeMap k G E (K k φ.mat s) := by
  cases E with
  | merge m =>
    rw [edgeMap,mb,combo k φ.mat (F.mulC (s m.i1) (s m.i2))
      (fun r => basisV k (splitLift m s r))]
    funext t
    obtain ⟨R,H,L⟩ := factors k m φ.mat s t
    have h := congrArg (· * R) (φ.map_mul (s m.i1) (s m.i2) (t m.j))
    simp only [fs,M,sum_mul] at h
    simp only [basisAct,L,edgeMap,mergeMap,fs,M,H]
    convert h using 1
    · exact sum_congr rfl fun i _ => by ring
    · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  | split m =>
    rw [edgeMap,sb,combo k φ.mat (fun r : Fin 2 × Fin 2 => F.comulC (s m.j) r.1 r.2)
      (fun r => basisV k (mergeLift m s r.1 r.2))]
    funext t
    obtain ⟨R,H,L⟩ := factors k m (fun a b => φ.mat b a) t s
    have h := congrArg (· * R) (φ.map_comul (s m.j) (t m.i1) (t m.i2))
    simp only [fs,M,sum_mul] at h
    simp only [basisAct,edgeMap,splitMap,fs,M,Fintype.sum_prod_type]
    convert h using 1
    · apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      have hh : K k φ.mat (mergeLift m s i j) t = _ := H i j
      rw [hh]
      ring
    · apply sum_congr rfl
      intro i _
      have hh : K k φ.mat s (splitLift m t i) = _ := L i
      rw [hh]
      ring

lemma edgeCombo (E : EdgeCobordism c d) {ι : Type} [Fintype ι]
    (a : ι → k.Carrier) (v : ι → StateSpace k c) :
    edgeMap k F E (fun t => ∑ i, a i * v i t) =
      fun t => ∑ i, a i * edgeMap k F E (v i) t := by
  funext t
  cases E <;> simp only [edgeMap,mergeMap,splitMap,sum2,M,mul_sum,mul_add,sum_add_distrib] <;>
    repeat' first | apply congrArg₂ (· + ·) | exact sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma edge (E : EdgeCobordism c d) (v : StateSpace k c) :
    tensorPower k d φ.mat (edgeMap k F E v) =
      edgeMap k G E (tensorPower k c φ.mat v) := by
  rw [expandV k v, edgeCombo k E v (basisV k), combo k φ.mat v (fun s => edgeMap k F E (basisV k s)),
    combo k φ.mat v (basisV k), edgeCombo k E v (fun s => tensorPower k c φ.mat (basisV k s))]
  simp only [edgeB k φ,basisAct]
  rfl

lemma tsum {n : ℕ} (B : Mat k) (f : (Fin c → Fin 2) → Fin n → k.Carrier) :
    tensorPower k c B (fun t => fieldFinSum k (f t)) =
      fun t => ∑ i, tensorPower k c B (fun u => f u i) t := by
  simpa only [fs,one_mul] using combo k B (fun _ : Fin n => 1) (fun i t => f t i)

lemma tscale (B : Mat k) (a : k.Carrier) (v : StateSpace k c) :
    tensorPower k c B (fun t => a * v t) = fun t => a * tensorPower k c B v t := by
  simpa using combo k B (fun _ : Unit => a) (fun _ => v)

lemma chain (D : LinkCube) (r : ℕ) (α : CubeCochain k D r) :
    cubeTensorMap k D φ.mat (r + 1) (cubeDiff k F D r α) =
    cubeDiff k G D r (cubeTensorMap k D φ.mat r α) := by
  funext w hw t
  unfold cubeTensorMap cubeDiff
  rw [tsum,fs]
  apply sum_congr rfl
  intro i _
  by_cases hi : w i = true
  · simp only [dif_pos hi,M]
    rw [tscale k φ.mat (koszulSign k w i) (edgeMap k F _ _),edge k φ]
  · have hz : tensorPower k (D.circles w) φ.mat (fun _ => 0) = fun _ => 0 := by
      simpa using tscale k (c := D.circles w) φ.mat 0 (fun _ => 0)
    simp only [dif_neg hi,Z,hz]

abbrev V := Fin 2 → Bool
def topV : V := fun _ => true
def mid (i : Fin 2) := toggleBit topV i
def botV : V := fun _ => false
def pairV (a b : Fin 2) : Fin 2 → Fin 2 := fun i => if i = 0 then a else b

lemma veq (v w : V) (h : v 0 = w 0) (g : v 1 = w 1) : v = w := by
  funext i
  fin_cases i
  exact h
  exact g

lemma vertices (v : V) : v = botV ∨ v = mid 0 ∨ v = mid 1 ∨ v = topV := by
  cases h : v 0 <;> cases g : v 1
  · exact Or.inl (veq _ _ h g)
  · exact Or.inr (Or.inl (veq _ _ h g))
  · exact Or.inr (Or.inr (Or.inl (veq _ _ h g)))
  · exact Or.inr (Or.inr (Or.inr (veq _ _ h g)))

abbrev C (r : ℕ) := CubeCochain k hopfCube r
def lo (x : C k 0) (a b : Fin 2) := x botV rfl (pairV a b)
def hi (x : C k 2) (a b : Fin 2) := x topV rfl (pairV a b)
def mi (x : C k 1) (i a : Fin 2) :=
  if i = 0 then x (mid 0) rfl (fun _ => a) else x (mid 1) rfl (fun _ => a)

lemma pairEq (s : Fin 2 → Fin 2) : pairV (s 0) (s 1) = s := by
  funext i
  fin_cases i <;> rfl
lemma singleEq (s : Fin 1 → Fin 2) : (fun _ : Fin 1 => s 0) = s := by
  funext i
  fin_cases i
  rfl
lemma ext0 {x y : C k 0} (h : ∀ a b, lo k x a b = lo k y a b) : x = y := by
  funext v hv
  change V at v
  rcases vertices v with rfl|rfl|rfl|rfl <;> try contradiction
  funext s
  change Fin 2 → Fin 2 at s
  simpa only [lo,pairEq s] using h (s 0) (s 1)
lemma ext1 {x y : C k 1} (h : ∀ i a, mi k x i a = mi k y i a) : x = y := by
  funext v hv
  change V at v
  rcases vertices v with rfl|rfl|rfl|rfl <;> try contradiction
  · funext s
    change Fin 1 → Fin 2 at s
    rw [← singleEq s]
    exact h 0 (s 0)
  · funext s
    change Fin 1 → Fin 2 at s
    rw [← singleEq s]
    exact h 1 (s 0)
lemma ext2 {x y : C k 2} (h : ∀ a b, hi k x a b = hi k y a b) : x = y := by
  funext v hv
  change V at v
  rcases vertices v with rfl|rfl|rfl|rfl <;> try contradiction
  funext s
  change Fin 2 → Fin 2 at s
  simpa only [hi,pairEq s] using h (s 0) (s 1)
lemma ext3 (x y : C k 3) : x = y := by
  funext v hv
  change V at v
  rcases vertices v with rfl|rfl|rfl|rfl <;> contradiction

def put (r : ℕ) (f : V → Fin 2 → Fin 2 → k.Carrier) : C k r :=
  fun v _ s => if h : hopfCube.circles v = 2 then
    f v (s ⟨0,by omega⟩) (s ⟨1,by omega⟩)
  else if g : hopfCube.circles v = 1 then f v (s ⟨0,by omega⟩) 0 else 0

def put1 (f : Fin 2 → Fin 2 → k.Carrier) : C k 1 :=
  put k 1 (fun v a _ => f (if v 0 then 1 else 0) a)
lemma mp1 (f : Fin 2 → Fin 2 → k.Carrier) (i a) : mi k (put1 k f) i a = f i a := by
  fin_cases i <;> rfl
lemma lp (f : Fin 2 → Fin 2 → k.Carrier) (a b) :
    lo k (put k 0 (fun _ => f)) a b = f a b := rfl
lemma hp (f : Fin 2 → Fin 2 → k.Carrier) (a b) :
    hi k (put k 2 (fun _ => f)) a b = f a b := rfl

variable (F : FrobAlg2 k)
abbrev D (r : ℕ) := cubeDiff k F hopfCube r
lemma raw0 (x : C k 0) (i a : Fin 2) :
    mi k (D k F 0 x) i a =
      fieldFinSum k (fun j : Fin 2 => if j = i then k.zero else
        k.mul k.one (fieldFinSum k (fun u : Fin 2 => fieldFinSum k (fun v : Fin 2 =>
          k.mul (F.mulC u v a) (lo k x u v))))) := by
  have E : x = put k 0 (fun _ => lo k x) := ext0 k (fun _ _ => rfl)
  rw [E]
  fin_cases i <;> rfl

lemma raw1 (x : C k 1) (a b : Fin 2) :
    hi k (D k F 1 x) a b =
      fieldFinSum k (fun i : Fin 2 =>
        k.mul (if i = 0 then k.one else k.neg k.one)
          (fieldFinSum k (fun u : Fin 2 => k.mul (F.comulC u a b) (mi k x i u)))) := by
  have E : x = put1 k (mi k x) := ext1 k (fun i a => (mp1 k _ i a).symm)
  rw [E]
  rfl

structure Laws (t u : k.Carrier) : Prop where
  inv : t * u = 1
  d0 : ∀ (x : C k 0) (i a : Fin 2), mi k (D k F 0 x) i a =
    if a = 0 then lo k x 0 0 else lo k x 0 1 + lo k x 1 0
  d1 : ∀ (x : C k 1) (a b : Fin 2), hi k (D k F 1 x) a b =
    if a = 0 ∧ b = 0 then 0 else
      t * (mi k x 0 (if a = b then 1 else 0) - mi k x 1 (if a = b then 1 else 0))

lemma krL : Laws k (krFrobAlg k) (fieldThree k) (k.inv (fieldThree k)) := by
  refine ⟨inv3 k, ?_, ?_⟩
  · intro x i a
    rw [raw0]
    fin_cases i <;> fin_cases a <;> simp [sum2,krFrobAlg,Z,O,M]
  · intro x a b
    rw [raw1]
    fin_cases a <;> fin_cases b <;> simp [sum2,krFrobAlg,Z,O,M,N,mul_add,sub_eq_add_neg]
lemma khL : Laws k (khFrobAlg k) 1 1 := by
  refine ⟨one_mul _, ?_, ?_⟩
  · intro x i a
    rw [raw0]
    fin_cases i <;> fin_cases a <;> simp [sum2,khFrobAlg,Z,O,M]
  · intro x a b
    rw [raw1]
    fin_cases a <;> fin_cases b <;> simp [sum2,khFrobAlg,Z,O,M,N,sub_eq_add_neg]

def coord {α : Type} (a b : α) (i : Fin 2) := if i = 0 then a else b
def IsoV (X : Type) := ∃ (f : X → (Fin 2 → k.Carrier)) (g : (Fin 2 → k.Carrier) → X),
    (∀ x, g (f x) = x) ∧ (∀ v, f (g v) = v)
variable {k F} {t u : k.Carrier} (L : Laws k F t u)
include L
lemma square (x : C k 0) : D k F 1 (D k F 0 x) = cubeCochainZero k hopfCube 2 := by
  apply ext2
  intro a b
  rw [L.d1,L.d0,L.d0]
  simp
  all_goals rfl

lemma zeroH : IsoV k (CubeH0 k F hopfCube) := by
  let g (v : Fin 2 → k.Carrier) : CubeH0 k F hopfCube :=
    ⟨put k 0 (fun _ => coord (coord 0 (v 0)) (coord (-(v 0)) (v 1))), by
      apply ext1
      intro i a
      rw [L.d0,lp,lp,lp]
      fin_cases i <;> change _ = (0 : k.Carrier) <;> simp [coord]⟩
  refine ⟨fun x => coord (lo k x.val 0 1) (lo k x.val 1 1),g,?_,?_⟩
  · intro x
    have H (a) := (L.d0 x.val 0 a).symm.trans
      (congrArg (fun y => mi k y 0 a) x.property)
    have h0 : lo k x.val 0 0 = 0 := H 0
    have h1 : lo k x.val 0 1 + lo k x.val 1 0 = 0 := H 1
    apply Subtype.ext
    apply ext0
    intro a b
    fin_cases a <;> fin_cases b <;> simp [g,lp,coord,h0,eq_neg_of_add_eq_zero_right h1]
  · intro v
    funext a
    fin_cases a <;> rfl

lemma middle (x y : CubeHSucc k F hopfCube 0) : x = y := by
  have H (z : {w : C k 1 // D k F 1 w = cubeCochainZero k hopfCube 2}) (a : Fin 2) :
      mi k z.val 1 a = mi k z.val 0 a := by
    have H' := (L.d1 z.val a 1).symm.trans (congrArg (fun w => hi k w a 1) z.property)
    have h : t * (mi k z.val 0 a - mi k z.val 1 a) = 0 := by
      fin_cases a <;> exact H'
    exact (sub_eq_zero.mp (show mi k z.val 0 a - mi k z.val 1 a = 0 by
      simpa only [← mul_assoc,mul_comm u t,L.inv,one_mul,mul_zero] using congrArg (u * ·) h)).symm
  induction x using Quot.inductionOn with
  | _ p =>
    induction y using Quot.inductionOn with
    | _ q =>
      let v := fun a => mi k p.val 0 a - mi k q.val 0 a
      apply Quot.sound
      refine ⟨put k 0 (fun _ a b => if a = 0 then v b else 0), ext1 k ?_⟩
      intro i a
      have E : mi k (cubeCochainAdd k hopfCube 1 p.val (cubeCochainNeg k hopfCube 1 q.val)) i a =
          mi k p.val i a - mi k q.val i a := by fin_cases i <;> rfl
      rw [E,L.d0,lp,lp,lp]
      fin_cases i <;> fin_cases a <;> simp [v,H p,H q]

lemma lastH : IsoV k (CubeHSucc k F hopfCube 1) := by
  let f : CubeHSucc k F hopfCube 1 → Fin 2 → k.Carrier :=
    Quot.lift (fun x => coord (hi k x.val 0 0) (hi k x.val 0 1 - hi k x.val 1 0)) (by
      rintro x y ⟨z,hz⟩
      have E (a b) : hi k x.val a b - hi k y.val a b = hi k (D k F 1 z) a b :=
        congrArg (fun w => hi k w a b) hz
      have h : hi k x.val 0 0 = hi k y.val 0 0 := sub_eq_zero.mp
        ((E 0 0).trans (L.d1 z 0 0))
      have h' : hi k x.val 0 1 - hi k y.val 0 1 = hi k x.val 1 0 - hi k y.val 1 0 :=
        ((E 0 1).trans (L.d1 z 0 1)).trans ((E 1 0).trans (L.d1 z 1 0)).symm
      rw [h]
      congr 1
      linear_combination h')
  let g (v : Fin 2 → k.Carrier) : CubeHSucc k F hopfCube 1 :=
    Quot.mk _ ⟨put k 2 (fun _ a b => if a = 0 then v b else 0),ext3 k _ _⟩
  refine ⟨f,g,?_,?_⟩
  · intro x
    induction x using Quot.inductionOn with
    | _ p =>
      apply Quot.sound
      let z := put1 k (fun i a => if i = 0 then u * (-hi k p.val 1 a) else 0)
      refine ⟨z,ext2 k ?_⟩
      intro a b
      change (if a = 0 then coord (hi k p.val 0 0) (hi k p.val 0 1 - hi k p.val 1 0) b
        else 0) - hi k p.val a b = hi k (D k F 1 z) a b
      rw [L.d1]
      fin_cases a <;> fin_cases b <;> simp [z,mp1,coord,← mul_assoc,L.inv]
  · intro v
    change coord (v 0) (v 1 - 0) = v
    rw [sub_zero]
    funext a
    fin_cases a <;> rfl

omit L in
lemma unk (k : FieldCharNe3) (F : FrobAlg2 k) : IsoV k (CubeH0 k F unknotCube) := by
  let g (v : Fin 2 → k.Carrier) : CubeH0 k F unknotCube :=
    ⟨fun _ _ s => v (s (0 : Fin 1)),by
      funext w hw
      contradiction⟩
  refine ⟨fun x a => x.val (fun _ => false) rfl (fun _ => a),g,?_,fun _ => rfl⟩
  intro x
  apply Subtype.ext
  funext w hw s
  have E : w = fun _ => false := funext fun i => Fin.elim0 i
  subst w
  exact congrArg (x.val (fun _ => false) rfl) (singleEq s)
end Sol

open Sol

theorem OMA.solution : type_of% @OMA.S_mo_92307.main := by
  refine ⟨fun k => ⟨rev _ (oneH k), oneOdd k, rev _ (twoH k), twoOdd k⟩,
    fun k => ⟨diag k, splitP k, (frobs k).1, (frobs k).2, iso k⟩, ?_, ?_⟩
  · intro k F G φ D
    refine ⟨?_, ?_, chain k φ D⟩
    · intro r x
      funext v hv
      exact inverse k _ _ φ.left_inv (x v hv)
    · intro r x
      funext v hv
      exact inverse k _ _ φ.right_inv (x v hv)
  · have a := krL F5Field
    have b := khL F5Field
    exact ⟨unk F5Field (krFrobAlg _), unk F5Field (khFrobAlg _),
      square a, square b, zeroH a, middle a, lastH a, zeroH b, middle b, lastH b⟩
