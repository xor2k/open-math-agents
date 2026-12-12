import OMAStatements.S_mo_444343
import Mathlib

open OMA.S_mo_444343 MvPolynomial Finset Module
namespace Newton
noncomputable section

abbrev V := Fin 3 → ℕ
abbrev P (K : Type) [CommSemiring K] := MvPolynomial (Fin 3) K

lemma mem3 {S : Finset V} {p : V} :
    p ∈ interiorPoints3 S ↔ InStrictInterior3 S p := by
  classical
  rw [interiorPoints3, mem_filter, and_iff_right_of_imp]
  intro h
  have b (j : Fin 3) : p j ∈ range (S.sup (fun v => v j) + 1) := by
    obtain ⟨v,hv,hl⟩ := h.2 (fun i => if i = j then 1 else 0)
      (by fin_cases j <;> simp)
    simp at hl
    exact mem_range.mpr (Nat.lt_succ_of_le ((show p j ≤ v j by omega).trans
      (le_sup (f := fun v : V => v j) hv)))
  exact mem_image.mpr ⟨((p 0,p 1),p 2), mem_product.mpr
    ⟨mem_product.mpr ⟨b 0,b 1⟩,b 2⟩, by funext i; fin_cases i <;> rfl⟩

lemma bound {S : Finset V} {p : V} (hp : p ∈ interiorPoints3 S) :
    0 < p 0 ∧ 0 < p 1 ∧ 0 < p 2 ∧ ∃ v ∈ S, p 0 + p 1 + p 2 < v 0 + v 1 + v 2 := by
  have h := (mem3.mp hp).2
  have b (j : Fin 3) : 0 < p j := by
    obtain ⟨v,hv,hl⟩ := h (fun i => if i = j then -1 else 0)
      (by fin_cases j <;> simp)
    simp at hl
    omega
  obtain ⟨v,hv,hl⟩ := h (fun _ => 1) (by simp)
  simp [Fin.sum_univ_succ] at hl
  exact ⟨b 0,b 1,b 2,v,hv,by omega⟩

variable {K : Type} [Field K]

lemma deg (e : Fin 3 →₀ ℕ) :
    e.sum (fun _ n => n) = e 0 + e 1 + e 2 := by
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_succ, add_assoc]

lemma noMult (f g : P K) (hf : f ≠ 0)
    (hg : g * f ∈ polySpace3 K (interiorPoints3 (newtonSupport3 f))) :
    g = 0 := by
  by_contra hn
  have hd := totalDegree_le_of_dvd_of_isDomain (dvd_mul_left f g) (mul_ne_zero hn hf)
  obtain ⟨e,he,ht⟩ := Finset.exists_mem_eq_sup _
    (show (g*f).support.Nonempty from support_nonempty.mpr (mul_ne_zero hn hf))
    (fun e => e.sum (fun _ n => n))
  obtain ⟨_,_,_,v,hv,hl⟩ := bound (hg e he)
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  have hb := le_totalDegree hu
  rw [deg] at hb
  change totalDegree f ≤ (g*f).support.sup (fun e => e.sum (fun _ n => n)) at hd
  rw [ht, deg] at hd
  exact (not_lt_of_ge (hb.trans hd)) hl

lemma spaceBasis (K : Type) [Field K] (I : Finset V) :
    Nonempty (Basis I K (polySpace3 K I)) := by
  let E : (Fin 3 →₀ ℕ) ≃ V := Finsupp.equivFunOnFinite
  let T := {e : Fin 3 →₀ ℕ | E e ∈ I}
  have eq : polySpace3 K I = restrictSupport K T := by
    ext f
    rw [restrictSupport, AddMonoidAlgebra.mem_supported]
    rfl
  rw [eq]
  exact ⟨(basisRestrictSupport K T).reindex
    (E.subtypeEquiv (p := fun e => E e ∈ I) (q := fun v => v ∈ I) (by simp))⟩

lemma addMem {S T : Finset V} {u v : V} (hu : u ∈ S) (hv : v ∈ T) :
    (fun i => u i + v i) ∈ minkowskiSum3 S T :=
  mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩

lemma swap (S T : Finset V) : minkowskiSum3 S T = minkowskiSum3 T S := by
  ext p
  constructor <;> intro hp <;> obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hp <;>
    obtain ⟨ha,hb⟩ := mem_product.mp hab <;>
    simpa [add_comm] using addMem hb ha

lemma incl (f g : P K) :
    (polySpace3 K (interiorPoints3 (newtonSupport3 f))).map (LinearMap.mulRight K g) ≤
      khovanskiiResSpace K f g := by
  rintro _ ⟨q,hq,rfl⟩ e he
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul q g he)
  have h := mem3.mp (hq a ha)
  have ht : (fun i => b i) ∈ newtonSupport3 g := mem_image.mpr ⟨b,hb,rfl⟩
  apply mem3.mpr
  obtain ⟨u,hu⟩ := h.1
  refine ⟨⟨_,addMem hu ht⟩,fun c hc => ?_⟩
  obtain ⟨v,hv,hl⟩ := h.2 c hc
  refine ⟨_,addMem hv ht,?_⟩
  simpa only [Finsupp.add_apply,Nat.cast_add,mul_add,sum_add_distrib,add_lt_add_iff_right]
    using hl

lemma algebraPart (K : Type) [Field K] (f g : P K)
    (hf : f ≠ 0) (_hg : g ≠ 0)
    (hs : ∀ a b : P K, b * g + a * f = 0 →
      ∃ c : P K, b = c * f ∧ a = -(c * g)) :
    khovanskiiRelSubmodule K f g ≤ khovanskiiResSpace K f g ∧
    (interiorPoints3 (newtonSupport3 f)).card + (interiorPoints3 (newtonSupport3 g)).card ≤
      (interiorPoints3 (minkowskiSum3 (newtonSupport3 f) (newtonSupport3 g))).card ∧
    finrank K (khovanskiiResSpace K f g ⧸
      (khovanskiiRelSubmodule K f g).comap (khovanskiiResSpace K f g).subtype) =
      (interiorPoints3 (minkowskiSum3 (newtonSupport3 f) (newtonSupport3 g))).card -
      (interiorPoints3 (newtonSupport3 f)).card -
      (interiorPoints3 (newtonSupport3 g)).card := by
  have le : khovanskiiRelSubmodule K f g ≤ khovanskiiResSpace K f g := by
    refine sup_le (incl f g) ?_
    unfold khovanskiiResSpace
    rw [swap]
    exact incl g f
  refine ⟨le,?_⟩
  let A := interiorPoints3 (newtonSupport3 f)
  let B := interiorPoints3 (newtonSupport3 g)
  let D := interiorPoints3 (minkowskiSum3 (newtonSupport3 f) (newtonSupport3 g))
  let L := ((LinearMap.mulRight K g).domRestrict (polySpace3 K A)).coprod
    ((LinearMap.mulRight K f).domRestrict (polySpace3 K B))
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨b,a⟩ h
    obtain ⟨c,hb,ha⟩ := hs a b h
    have hc := noMult f c hf (hb ▸ b.property)
    apply Prod.ext <;> apply Subtype.ext
    · simpa [hc] using hb
    · simpa [hc] using ha
  have hr : LinearMap.range L = khovanskiiRelSubmodule K f g := by
    unfold L
    rw [LinearMap.range_coprod, LinearMap.range_domRestrict,
      LinearMap.range_domRestrict]
    rfl
  let b (I : Finset V) := (spaceBasis K I).some
  let fd (I : Finset V) : Module.Finite K (polySpace3 K I) := Module.Finite.of_basis (b I)
  have dim (I : Finset V) : finrank K (polySpace3 K I) = I.card := by
    rw [finrank_eq_card_basis (b I),Fintype.card_coe]
  have dr : finrank K (khovanskiiRelSubmodule K f g) = A.card + B.card := by
    rw [← hr, LinearMap.finrank_range_of_inj hi, finrank_prod, dim, dim]
  let : Module.Finite K (khovanskiiResSpace K f g) := fd D
  have eq := ((khovanskiiRelSubmodule K f g).comap
    (khovanskiiResSpace K f g).subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe le).finrank_eq,dr,
    show finrank K (khovanskiiResSpace K f g) = D.card from dim D] at eq
  unfold A B D at eq
  omega

structure Shape (S : Finset V) (n b : ℕ) : Prop where
  top : ∀ p ∈ S, p 0 + p 1 + p 2 ≤ n + b
  base : ![0,0,b] ∈ S
  x : ![n,0,b] ∈ S
  y : ![0,n,b] ∈ S
  z : ![0,0,n+b] ∈ S
  extra : ∃ t, ![t,0,0] ∈ S

lemma shapeAdd {S T : Finset V} {n b m : ℕ} (h : Shape S n b) (k : Shape T m 0) :
    Shape (minkowskiSum3 S T) (n+m) b := by
  constructor
  · intro p hp
    obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hp
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    have := h.top u hu
    have := k.top v hv
    dsimp
    omega
  · convert addMem h.base k.base using 1
    funext i; fin_cases i <;> rfl
  · convert addMem h.x k.x using 1
    funext i; fin_cases i <;> rfl
  · convert addMem h.y k.y using 1
    funext i; fin_cases i <;> rfl
  · convert addMem h.z k.z using 1
    funext i
    fin_cases i <;> simp
    omega
  · obtain ⟨t,ht⟩ := h.extra
    refine ⟨t,?_⟩
    convert addMem ht k.base using 1
    funext i; fin_cases i <;> rfl

lemma shapeSimplex (d : ℕ) : Shape (simplex3Vertices d) d 0 := by
  constructor
  · intro p hp
    simp [simplex3Vertices] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> simp
  all_goals simp [simplex3Vertices]

lemma inside {S : Finset V} {n b : ℕ} (h : Shape S n b) (hb : b ≤ 1)
    (p : V) (hx : 0 < p 0) (hy : 0 < p 1) (hz : 0 < p 2)
    (hs : p 0 + p 1 + p 2 < n + b) : p ∈ interiorPoints3 S := by
  apply mem3.mpr
  refine ⟨⟨_,h.base⟩,fun c hc => ?_⟩
  let a := max (c 0) (max (c 1) (c 2))
  have a0 : c 0 ≤ a := by unfold a; omega
  have a1 : c 1 ≤ a := by unfold a; omega
  have a2 : c 2 ≤ a := by unfold a; omega
  simp [Fin.sum_univ_succ]
  have z : (b : ℤ) ≤ p 2 := by omega
  by_cases ha : 0 < a
  · have ineq : c 0 * p 0 + (c 1 * p 1 + c 2 * p 2) < a * n + c 2 * b := by
      have hh := mul_lt_mul_of_pos_left
        (show (p 0 : ℤ) + p 1 + p 2 < (n : ℤ) + b by omega) ha
      nlinarith [mul_le_mul_of_nonneg_right a0 (Int.natCast_nonneg (p 0)),
        mul_le_mul_of_nonneg_right a1 (Int.natCast_nonneg (p 1)),
        mul_le_mul_of_nonneg_right a2 (sub_nonneg.mpr z)]
    have cases : a = c 0 ∨ a = c 1 ∨ a = c 2 := by unfold a; omega
    rcases cases with e|e|e
    · exact ⟨_,h.x,by simpa [e] using ineq⟩
    · exact ⟨_,h.y,by simpa [e] using ineq⟩
    · exact ⟨_,h.z,by simpa [e,mul_add] using ineq⟩
  · by_cases eq : c 0 = 0 ∧ c 1 = 0
    · obtain ⟨t,ht⟩ := h.extra
      refine ⟨_,ht,?_⟩
      simpa [eq.1,eq.2] using mul_neg_of_neg_of_pos (show c 2 < 0 by omega)
        (show (0 : ℤ) < p 2 by omega)
    refine ⟨_,h.base,?_⟩
    simp
    have hx' : (1 : ℤ) ≤ p 0 := by omega
    have hy' : (1 : ℤ) ≤ p 1 := by omega
    nlinarith [mul_le_mul_of_nonpos_left hx' (show c 0 ≤ 0 by omega),
      mul_le_mul_of_nonpos_left hy' (show c 1 ≤ 0 by omega),
      mul_le_mul_of_nonpos_left z (show c 2 ≤ 0 by omega),show c 0 + c 1 < 0 by omega]

lemma hockey (k n : ℕ) : (∑ i ∈ range n, i.choose k) = n.choose (k+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

lemma countShape {S : Finset V} {n b : ℕ} (h : Shape S n b) (hb : b ≤ 1) :
    (interiorPoints3 S).card = (n+b-1).choose 3 := by
  let T := (range (n+b-1)).sigma (fun i => (range i).sigma (fun j => range j))
  have card : T.card = (n+b-1).choose 3 := by
    simp only [T, card_sigma,card_range]
    have hh (i : ℕ) : (∑ j ∈ range i, j) = i.choose 2 := by
      simpa using hockey 1 i
    simp_rw [hh]
    exact hockey 2 _
  rw [← card]
  apply card_bij (fun p _ => ⟨p 0 + p 1 + p 2 - 1, p 0 + p 1 - 1, p 0 - 1⟩)
  · intro p hp
    obtain ⟨hx,hy,hz,v,hv,hl⟩ := bound hp
    have := h.top v hv
    simp [T]
    omega
  · intro p hp q hq e
    obtain ⟨hx,hy,hz,_⟩ := bound hp
    obtain ⟨hx',hy',hz',_⟩ := bound hq
    have e1 := congrArg (fun t : Σ _ : ℕ, Σ _ : ℕ, ℕ => t.1) e
    have e2 := congrArg (fun t : Σ _ : ℕ, Σ _ : ℕ, ℕ => t.2.1) e
    have e3 := congrArg (fun t : Σ _ : ℕ, Σ _ : ℕ, ℕ => t.2.2) e
    dsimp at e1 e2 e3
    funext i
    fin_cases i <;> simp <;> omega
  · rintro ⟨i,j,k⟩ ht
    simp [T] at ht
    refine ⟨![k+1,j-k,i-j],inside h hb _ (by simp) (by simp; omega)
      (by simp; omega) (by simp; omega),?_⟩
    simp
    omega

lemma choose3 (d : ℕ) (hd : 1 ≤ d) :
    6 * ((d-1).choose 3 : ℤ) = ((d : ℤ)-1)*(d-2)*(d-3) := by
  have he := congrArg (fun t : ℕ => (t : ℤ))
    (Nat.descFactorial_eq_factorial_mul_choose (d-1) 3)
  by_cases h : d < 3
  · interval_cases d <;> decide
  norm_num [Nat.descFactorial, Nat.factorial, Nat.cast_sub hd,
    Nat.cast_sub (show 2 ≤ d-1 by omega), Nat.cast_sub (show 1 ≤ d-1 by omega)] at he
  linear_combination -he

lemma genus (d e : ℕ) (hd : 1 ≤ d) (he : 1 ≤ e) :
    2 * ((d+e-1).choose 3 - (d-1).choose 3 - (e-1).choose 3) =
      d * e * (d+e) + 2 - 4*d*e := by
  have eq : 2 * (((d+e-1).choose 3 : ℤ) - (d-1).choose 3 - (e-1).choose 3) =
      (d:ℤ)*e*(d+e) + 2 - 4*d*e := by
    have h := choose3 (d+e) (by omega)
    rw [Nat.cast_add] at h
    apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
    linear_combination h - choose3 d hd - choose3 e he
  have eq' : 2 * ((d+e-1).choose 3 : ℤ) + ↑(4*d*e : ℕ) =
      ↑(d*e*(d+e) : ℕ) + 2 + 2*((d-1).choose 3 : ℤ) + 2*((e-1).choose 3 : ℤ) := by
    push_cast
    linear_combination eq
  omega

def ex (x y z : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![x,y,z]
def term (x y z : ℕ) (a : ℤ) := (monomial (ex x y z) a : P ℤ)

lemma ex0 (x y z : ℕ) : ex x y z 0 = x := rfl
lemma ex1 (x y z : ℕ) : ex x y z 1 = y := rfl
lemma ex2 (x y z : ℕ) : ex x y z 2 = z := rfl

lemma tc (a : ℤ) : (C a : P ℤ) = term 0 0 0 a := by
  have he : ex 0 0 0 = 0 := by
    ext i; fin_cases i <;> simp [ex0,ex1,ex2]
  rw [term,he,C_apply]

lemma tx : (X 0 : P ℤ) = term 1 0 0 1 := by
  have he : ex 1 0 0 = Finsupp.single 0 1 := by
    ext i; fin_cases i <;> simp [ex0,ex1,ex2]
  rw [term,he,X]
lemma ty : (X 1 : P ℤ) = term 0 1 0 1 := by
  have he : ex 0 1 0 = Finsupp.single 1 1 := by
    ext i; fin_cases i <;> simp [ex0,ex1,ex2]
  rw [term,he,X]
lemma tz : (X 2 : P ℤ) = term 0 0 1 1 := by
  have he : ex 0 0 1 = Finsupp.single 2 1 := by
    ext i; fin_cases i <;> simp [ex0,ex1,ex2]
  rw [term,he,X]

lemma t2 : (2 : P ℤ) = term 0 0 0 2 := by rw [← tc]; norm_num
lemma t3 : (3 : P ℤ) = term 0 0 0 3 := by rw [← tc]; norm_num
lemma t6 : (6 : P ℤ) = term 0 0 0 6 := by rw [← tc]; norm_num

lemma tm (x y z u v w : ℕ) (a b : ℤ) :
    term x y z a * term u v w b = term (x+u) (y+v) (z+w) (a*b) := by
  have he : ex x y z + ex u v w = ex (x+u) (y+v) (z+w) := by
    ext i; fin_cases i <;> rfl
  rw [term,term,monomial_mul,he,term]

lemma tp (x y z n : ℕ) (a : ℤ) :
    term x y z a ^ n = term (n*x) (n*y) (n*z) (a^n) := by
  have he : n • ex x y z = ex (n*x) (n*y) (n*z) := by
    ext i; fin_cases i <;> simp [Finsupp.smul_apply,ex0,ex1,ex2]
  rw [term,monomial_pow,he,term]

lemma cf (x y z : ℕ) (a : ℤ) (e : Fin 3 →₀ ℕ) :
    coeff e (term x y z a) = if x = e 0 ∧ y = e 1 ∧ z = e 2 then a else 0 := by
  have he : ex x y z = e ↔ x = e 0 ∧ y = e 1 ∧ z = e 2 := by
    simp [Finsupp.ext_iff, Fin.forall_fin_succ,ex0,ex1,ex2]
  simp [term,coeff_monomial,he]

lemma vertex {x y z : ℕ} {f : P ℤ} (h : coeff (ex x y z) f ≠ 0) :
    ![x,y,z] ∈ newtonSupport3 f :=
  mem_image.mpr ⟨_,mem_support_iff.mpr h,rfl⟩

set_option maxHeartbeats 2000000 in
lemma realShape (m : ℤ) (hm : m ≠ 0) : Shape (newtonSupport3 (questionRealPoly m)) 4 1 := by
  constructor
  · intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    by_contra hl
    apply mem_support_iff.mp he
    dsimp at hl
    simp only [questionRealPoly,tx,ty,tz,tc,t3,t6,tm,tp,coeff_add,coeff_sub,cf]
    simp (disch := omega) only [if_neg,sub_zero,add_zero]
  case' extra => refine ⟨2,?_⟩
  all_goals
    apply vertex
    simp only [questionRealPoly,tx,ty,tz,tc,t3,t6,tm,tp,coeff_add,coeff_sub,cf,ex0,ex1,ex2]
    norm_num [hm]

set_option maxHeartbeats 2000000 in
lemma imagShape (m : ℤ) (hm : m ≠ 0) : Shape (newtonSupport3 (questionImagPoly m)) 6 0 := by
  constructor
  · intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    by_contra hl
    apply mem_support_iff.mp he
    dsimp at hl
    simp only [questionImagPoly,tx,ty,tz,tc,t2,t3,t6,tm,tp,coeff_add,coeff_sub,cf]
    simp (disch := omega) only [if_neg,sub_zero,add_zero]
  case' extra => refine ⟨0,?_⟩
  all_goals
    apply vertex
    simp only [questionImagPoly,tx,ty,tz,tc,t2,t3,t6,tm,tp,coeff_add,coeff_sub,cf,ex0,ex1,ex2]
    norm_num [hm]

lemma shapeUnion {S T : Finset V} (h : Shape S 4 1) (k : Shape T 6 0) :
    Shape (S ∪ T) 6 0 := by
  refine ⟨?_,mem_union_right _ k.base,mem_union_right _ k.x,mem_union_right _ k.y,
    mem_union_right _ k.z,0,mem_union_right _ k.base⟩
  intro p hp
  rcases mem_union.mp hp with hp|hp
  · exact (h.top p hp).trans (by decide)
  · exact k.top p hp

lemma slice {S : Finset V} (h : Shape S 6 0) :
    (interiorPoints2 ((S.filter (fun v => v 2 = 0)).image
      (fun v => ![v 0,v 1]))).card = 10 := by
  classical
  let U := (S.filter (fun v => v 2 = 0)).image (fun v => ![v 0,v 1])
  let T := ((range 6) ×ˢ (range 6)).filter
    (fun p => 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 6)
  have ht : T.card = 10 := by decide
  change (interiorPoints2 U).card = 10
  rw [← ht]
  apply card_bij (fun p _ => (p 0,p 1))
  · intro p hp
    have hh : InStrictInterior2 U p := (mem_filter.mp hp).2
    obtain ⟨u,_,hx⟩ := hh.2 ![-1,0] (by simp)
    obtain ⟨v,_,hy⟩ := hh.2 ![0,-1] (by simp)
    obtain ⟨w,hw,hs⟩ := hh.2 ![1,1] (by simp)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    have := h.top a (mem_filter.mp ha).1
    simp [Fin.sum_univ_succ] at hx hy hs
    simp [T]
    omega
  · intro p hp q hq e
    simp at e
    funext i; fin_cases i <;> simp [e]
  · rintro ⟨x,y⟩ hp
    simp [T] at hp
    have lift (a b : ℕ) (hab : ![a,b,0] ∈ S) : ![a,b] ∈ U :=
      mem_image.mpr ⟨_,mem_filter.mpr ⟨hab,rfl⟩,rfl⟩
    have ho := lift 0 0 h.base
    have hx := lift 6 0 h.x
    have hy := lift 0 6 h.y
    refine ⟨![x,y],mem_filter.mpr ⟨?_,⟨⟨_,ho⟩,?_⟩⟩,rfl⟩
    · have bx : 6 ≤ U.sup (fun v => v 0) := le_sup (f := fun v => v 0) hx
      have by' : 6 ≤ U.sup (fun v => v 1) := le_sup (f := fun v => v 1) hy
      exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨
        mem_range.mpr (Nat.lt_succ_of_le (le_trans (show x ≤ 6 by omega) bx)),
        mem_range.mpr (Nat.lt_succ_of_le (le_trans (show y ≤ 6 by omega) by'))⟩,rfl⟩
    intro c hc
    simp [Fin.sum_univ_succ]
    have xx : (1:ℤ) ≤ x := by omega
    have yy : (1:ℤ) ≤ y := by omega
    have ss : (x:ℤ)+y < 6 := by omega
    by_cases h1 : 0 < c 0 ∧ c 1 ≤ c 0
    · refine ⟨_,hx,?_⟩
      simp
      nlinarith [mul_lt_mul_of_pos_left ss h1.1,
        mul_le_mul_of_nonneg_right h1.2 (Int.natCast_nonneg y)]
    by_cases h2 : 0 < c 1
    · refine ⟨_,hy,?_⟩
      simp
      nlinarith [mul_lt_mul_of_pos_left ss h2,
        mul_le_mul_of_nonneg_right (show c 0 ≤ c 1 by omega) (Int.natCast_nonneg x)]
    refine ⟨_,ho,?_⟩
    simp
    nlinarith [mul_le_mul_of_nonpos_left xx (show c 0 ≤ 0 by omega),
      mul_le_mul_of_nonpos_left yy (show c 1 ≤ 0 by omega),show c 0+c 1 < 0 by omega]

end
end Newton

open Newton

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_444343.main := by
  refine ⟨algebraPart,?_,?_,?_,?_⟩
  · intro m
    dsimp [questionRealPoly,questionImagPoly]
    constructor <;> ring
  · intro m hm
    have r := realShape m hm
    have i := imagShape m hm
    have u := shapeUnion r i
    refine ⟨slice u,?_,?_,?_,?_,?_⟩
    · rw [countShape u (by decide)]
      decide
    · rw [countShape r (by decide)]
      decide
    · rw [countShape i (by decide)]
      decide
    · rw [countShape (shapeAdd r i) (by decide)]
      decide
    · rw [countShape (shapeAdd r i) (by decide),countShape r (by decide),countShape i (by decide)]
      decide
  · intro d _
    exact countShape (shapeSimplex d) (by decide)
  · intro d e hd he
    rw [countShape (shapeAdd (shapeSimplex d) (shapeSimplex e)) (by decide),
      countShape (shapeSimplex d) (by decide),countShape (shapeSimplex e) (by decide)]
    exact ⟨rfl,genus d e hd he⟩
