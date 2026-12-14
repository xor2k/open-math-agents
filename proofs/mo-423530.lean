import OMAStatements.S_mo_423530
import Mathlib

open OMA.S_mo_423530 Finset

namespace Nak

lemma sn {R : Type} [AddCommMonoid R] (n : ℕ) (g : ℕ → R) :
    sumNat 0 (· + ·) n g = ∑ i ∈ range n, g i := by
  induction n <;> simp_all [sumNat, sum_range_succ]

lemma bc (n : ℕ) (F : ℕ → ℤ) (i j : ℕ) :
    nakagawaBasisMul n F i j = nakagawaBasisMul n F j i := by
  by_cases e : i = j
  · rw [e]
  rcases lt_or_gt_of_ne e with h | h
  · have hj : j ≠ 0 := by omega
    simp [nakagawaBasisMul, hj, h.le, not_le.mpr h]
  · have hi : i ≠ 0 := by omega
    simp [nakagawaBasisMul, hi, h.le, not_le.mpr h]

lemma mc (n : ℕ) (F u v : ℕ → ℤ) (k : ℕ) :
    nakagawaMul n F u v k = nakagawaMul n F v u k := by
  simp only [nakagawaMul, sn]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [bc, mul_comm (u i)]

lemma ml (n : ℕ) (F u : ℕ → ℤ) (k : ℕ) (hk : k < n) :
    nakagawaMul n F nakagawaOne u k = u k := by
  have hn : 0 < n := by omega
  simp only [nakagawaMul, sn]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hn)]
  · simp [nakagawaOne, nakagawaBasisMul, basisVec, mul_ite, hk]
  · intro i _ hi
    simp [nakagawaOne, basisVec, hi]

lemma scale (n : ℕ) (F u v : ℕ → ℤ) (c : ℤ) (k : ℕ) :
    scaleEmbed c (nakagawaMul n (scaleForm c F) u v) k =
      nakagawaMul n F (scaleEmbed c u) (scaleEmbed c v) k := by
  have h (x : ℕ → ℤ) (i : ℕ) : scaleEmbed c x i = (if i = 0 then 1 else c) * x i := by
    by_cases e : i = 0 <;> simp [e, scaleEmbed]
  simp only [h, nakagawaMul, sn, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases ei : i = 0
  · subst i
    by_cases e : k = j <;> simp [nakagawaBasisMul, basisVec, e] <;> ring
  by_cases ej : j = 0
  · subst j
    by_cases e : k = i <;> simp [nakagawaBasisMul, basisVec, e, ei] <;> ring
  simp only [nakagawaBasisMul, ei, ej, if_false, scaleForm]
  split_ifs <;> ring

lemma diag (n : ℕ) (c : ℤ) :
    prodNat (n+1) (fun k => if k = 0 then 1 else c) = c ^ n := by
  induction n with
  | zero => simp [prodNat]
  | succ n ih => rw [prodNat, ih, pow_succ, if_neg (by omega)]

section
variable {R : Type} [CommRing R] (x : R)

lemma pm (n : ℕ) : powMon 1 (· * ·) x n = x ^ n := by
  induction n <;> simp_all [powMon, pow_succ]

lemma zm (z : ℤ) : zsmulGrp 0 (· + ·) Neg.neg z x = (z : R) * x := by
  have aux (n : ℕ) : zsmulGrp.nsmul 0 (· + ·) x n = (n : R) * x := by
    induction n <;> simp_all [zsmulGrp.nsmul, add_mul]
  cases z <;> simp [zsmulGrp, aux, add_mul]

def W (f : ℕ → R) (k : ℕ) := ∑ r ∈ range k, f r * x ^ (k-r)

lemma step (f : ℕ → R) (k : ℕ) :
    W x f (k+1) = (W x f k + f k) * x := by
  unfold W
  rw [sum_range_succ, add_mul, sum_mul]
  congr 1
  · refine sum_congr rfl fun r hr => ?_
    simp only [mem_range] at hr
    rw [show k+1-r = k-r+1 by omega, pow_succ, mul_assoc]
  · simp

def S (f : ℕ → R) (d k : ℕ) := ∑ l ∈ range (k+1), f (d-l) * W x f l

-- Moving one step along a fixed diagonal gives the product recurrence.
lemma prodW (f : ℕ → R) (i j : ℕ) :
    W x f i * W x f j = S x f (i+j) (i+j) - S x f (i+j) j - S x f (i+j) i := by
  induction i generalizing j with
  | zero => simp [S, W]
  | succ i ih =>
    have h := ih (j+1)
    rw [Nat.succ_add, ← Nat.add_succ]
    have hs (k : ℕ) : S x f (i+(j+1)) (k+1) =
        S x f (i+(j+1)) k + f (i+(j+1)-(k+1)) * W x f (k+1) :=
      sum_range_succ _ _
    rw [hs j, show i+(j+1)-(j+1) = i by omega, step] at h
    rw [hs i, show i+(j+1)-(i+1) = j by omega, step]
    linear_combination h

def tr (n : ℕ) (F : ℕ → ℤ) (i : ℕ) : R := if i ≤ n then F i else 0

def B (F : ℕ → ℤ) (i : ℕ) := nakagawaOmega 0 1 (· + ·) Neg.neg (· * ·) F x i

lemma bw {n i : ℕ} (F : ℕ → ℤ) (hi : i ≤ n) (hp : i ≠ 0) :
    B x F i = W x (tr n F) i := by
  simp only [B, nakagawaOmega, if_neg hp, sn, pm, zm, W]
  exact sum_congr rfl fun r hr => by rw [tr, if_pos ((mem_range.mp hr).le.trans hi)]

lemma pad (n : ℕ) (f : ℕ → R) (hf : ∀ l, n < l → W x f l = 0) (d k : ℕ) :
    S x f d k = (∑ l ∈ range n, if l ≤ k then f (d-l) * W x f l else 0) +
      (if n ≤ k then f (d-n) * W x f n else 0) := by
  rw [← sum_range_succ (fun l => if l ≤ k then f (d-l) * W x f l else 0),
    ← sum_filter]
  unfold S
  symm
  apply sum_subset
  · intro l hl
    simp at hl ⊢
    omega
  · intro l hl hn
    simp at hl hn
    rw [hf l (by omega), mul_zero]

set_option maxHeartbeats 1500000 in
lemma sorted {n i j : ℕ} (F : ℕ → ℤ) (hi : i ≠ 0) (hij : i ≤ j) (hj : j < n)
    (root : W x (tr n F) n = -(F n : R)) :
    (∑ k ∈ range n, (nakagawaBasisMul n F i j k : R) * B x F k) =
      B x F i * B x F j := by
  have jp : j ≠ 0 := by omega
  have hf (l : ℕ) (hl : n < l) : W x (tr n F) l = 0 := by
    induction l with
    | zero => omega
    | succ l ih =>
      rw [step]
      by_cases h : n = l
      · subst l
        simp [root, tr]
      · rw [ih (by omega), tr, if_neg (by omega)]
        simp
  rw [bw x F (show i ≤ n by omega) hi, bw x F hj.le jp, prodW]
  simp only [pad x n _ hf, if_neg (show ¬ n ≤ j by omega), if_neg (show ¬ n ≤ i by omega),
    add_zero, root]
  set C : R := if n ≤ i+j then (tr n F (i+j-n) : R) * (-(F n : R)) else 0
  rw [add_sub_right_comm, add_sub_right_comm _ C, ← sum_sub_distrib, ← sum_sub_distrib]
  have hc : C = ∑ k ∈ range n, if k = 0 then C else 0 := by
    simp [show 0 < n by omega]
  rw [hc, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  simp only [mem_range] at hk
  by_cases e : k = 0
  · subst k
    simp only [nakagawaBasisMul, if_neg hi, if_neg jp, if_pos hij, if_true,
      B, nakagawaOmega, W, range_zero, sum_empty, mul_zero, C, tr, ge_iff_le]
    split_ifs <;> first | omega | push_cast; ring
  rw [bw x F hk.le e]
  simp only [nakagawaBasisMul, if_neg hi, if_neg jp, if_pos hij, if_neg e, tr,
    ge_iff_le, add_zero]
  split_ifs <;> first | omega | push_cast; ring

lemma basisProd {n : ℕ} (F : ℕ → ℤ) (root : W x (tr n F) n = -(F n : R))
    (i j : ℕ) (hi : i < n) (hj : j < n) :
    (∑ k ∈ range n, (nakagawaBasisMul n F i j k : R) * B x F k) =
      B x F i * B x F j := by
  wlog h : i ≤ j generalizing i j
  · rw [bc, mul_comm (B x F i)]
    exact this j i hj hi (by omega)
  by_cases e : i = 0
  · subst i
    have h0 : B x F 0 = 1 := by simp [B, nakagawaOmega]
    simp [nakagawaBasisMul, basisVec, Int.cast_ite, ite_mul, hj, h0]
  exact sorted x F e h hj root

def ev (n : ℕ) (b : ℕ → R) (u : ℕ → ℤ) := ∑ k ∈ range n, (u k : R) * b k

lemma plus (n : ℕ) (b : ℕ → R) (u v : ℕ → ℤ) :
    ev n b (vecAdd u v) = ev n b u + ev n b v := by
  simp [ev, vecAdd, add_mul, sum_add_distrib]

def L (n : ℕ) (b : ℕ → R) : AddSubgroup R where
  carrier := Set.range (ev n b)
  zero_mem' := ⟨fun _ => 0, by simp [ev]⟩
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨vecAdd u v, plus n b u v⟩
  neg_mem' := by
    rintro _ ⟨u, rfl⟩
    exact ⟨fun i => -u i, by simp [ev, sum_neg_distrib]⟩

lemma single {n k : ℕ} (b : ℕ → R) (hk : k < n) :
    ev n b (basisVec k) = b k := by
  simp [ev, basisVec, Int.cast_ite, ite_mul, hk]

lemma gen {n k : ℕ} (b : ℕ → R) (hk : k < n) : b k ∈ L n b :=
  ⟨basisVec k, single b hk⟩

lemma times (A : AddSubgroup R) (z : ℤ) {a : R} (ha : a ∈ A) : (z : R) * a ∈ A := by
  rw [← zsmul_eq_mul]
  exact A.zsmul_mem ha z

lemma mono {n : ℕ} (F : ℕ → ℤ) (h : F 0 = 1) :
    (∀ u, ∃ c, ev n (x ^ ·) c = ev n (B x F) u) ∧
    (∀ c, ∃ u, ev n (B x F) u = ev n (x ^ ·) c) := by
  have up (k : ℕ) (hk : k < n) : B x F k ∈ L n (x ^ ·) := by
    by_cases e : k = 0
    · simpa [e, B, nakagawaOmega] using gen (x ^ ·) hk
    simp only [B, nakagawaOmega, if_neg e, sn, zm, pm]
    exact AddSubgroup.sum_mem _ fun r _ =>
      times _ _ (gen (x ^ ·) (show k-r < n by omega))
  have down (k : ℕ) (hk : k < n) : x ^ k ∈ L n (B x F) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have g := gen (B x F) hk
      cases k with
      | zero => simpa [B, nakagawaOmega] using g
      | succ k =>
        have eq : B x F (k+1) = x ^ (k+1) +
            ∑ r ∈ range k, (F (r+1) : R) * x ^ (k+1-(r+1)) := by
          simp [B, nakagawaOmega, sn, zm, pm, sum_range_succ', h, add_comm]
        rw [eq] at g
        have t : (∑ r ∈ range k, (F (r+1) : R) * x ^ (k+1-(r+1))) ∈ L n (B x F) :=
          AddSubgroup.sum_mem _ fun r _ => times _ _ (ih _ (by omega) (by omega))
        simpa using (L n (B x F)).sub_mem g t
  constructor
  · intro u
    change ev n (B x F) u ∈ L n (x ^ ·)
    exact AddSubgroup.sum_mem _ fun k hk => times _ _ (up k (mem_range.mp hk))
  · intro c
    change ev n (x ^ ·) c ∈ L n (B x F)
    exact AddSubgroup.sum_mem _ fun k hk => times _ _ (down k (mem_range.mp hk))

lemma mult {n : ℕ} (F u v : ℕ → ℤ) (root : W x (tr n F) n = -(F n : R)) :
    ev n (B x F) (nakagawaMul n F u v) = ev n (B x F) u * ev n (B x F) v := by
  simp only [ev, nakagawaMul, sn, Int.cast_sum, Int.cast_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  simp only [mul_assoc]
  rw [← mul_sum, ← mul_sum, basisProd x F root i j (mem_range.mp hi) (mem_range.mp hj)]
  ring

lemma realize (n : ℕ) (F : ℕ → ℤ) (hn : 2 ≤ n)
    (hr : sumNat 0 (· + ·) (n+1) (fun r =>
      zsmulGrp 0 (· + ·) Neg.neg (F r) (powMon 1 (· * ·) x (n-r))) = 0) :
    let E := nakagawaEval 0 1 (· + ·) Neg.neg (· * ·) n F x
    let P := polyEval 0 1 (· + ·) Neg.neg (· * ·) n x
    E nakagawaOne = 1 ∧ (∀ u v, E (vecAdd u v) = E u + E v) ∧
    (∀ u v, E (nakagawaMul n F u v) = E u * E v) ∧
    (F 0 = 1 → (∀ u, ∃ c, P c = E u) ∧ (∀ c, ∃ u, E u = P c)) := by
  have root : W x (tr n F) n = -(F n : R) := by
    simp only [sn, zm, pm, sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hr
    rw [← eq_neg_of_add_eq_zero_left hr]
    exact sum_congr rfl fun r h => by rw [tr, if_pos (mem_range.mp h).le]
  have E : nakagawaEval 0 1 (· + ·) Neg.neg (· * ·) n F x = ev n (B x F) := by
    funext u
    simp only [nakagawaEval, sn, zm, ev, B]
  have P : polyEval 0 1 (· + ·) Neg.neg (· * ·) n x = ev n (x ^ ·) := by
    funext u
    simp only [polyEval, sn, zm, ev, pm]
  rw [E, P]
  refine ⟨?_, plus _ _, fun u v => mult x F u v root, mono x F⟩
  rw [nakagawaOne, single _ (show 0 < n by omega)]
  simp [B, nakagawaOmega]

end

abbrev Q := ℤ × ℤ
abbrev T := ℤ × ℤ × ℤ
abbrev D := ℤ × ℤ × ℤ × ℤ

def qmap (t m : ℤ) (u : Q) : Q := (u.1 + u.2*t, u.2*m)

lemma qindex (F G : T) (t m : ℤ) (hm : m ≠ 0)
    (h : ∀ u v, qmap t m (quadMul F u v) = quadMul G (qmap t m u) (qmap t m v)) :
    quadDisc F = m*m*quadDisc G := by
  obtain ⟨a,b,c⟩ := F
  obtain ⟨A,B,C⟩ := G
  have e := h (0,1) (0,1)
  simp [qmap, quadMul] at e
  have k : b = m*B - 2*t := by
    apply mul_right_cancel₀ hm
    linear_combination -e.2
  simp only [quadDisc]
  linear_combination 4 * e.1 + (b + m*B + 2*t) * k

lemma qhom (F G : T) (t m : ℤ) (h : quadDisc F = m*m*quadDisc G)
    (k : F.2.1 = m*G.2.1 - 2*t) (u v : Q) :
    qmap t m (quadMul F u v) = quadMul G (qmap t m u) (qmap t m v) := by
  obtain ⟨a,b,c⟩ := F
  obtain ⟨A,B,C⟩ := G
  dsimp at k
  subst b
  simp only [quadDisc] at h
  simp only [qmap, quadMul, Prod.mk.injEq]
  constructor
  · apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
    linear_combination (u.2*v.2) * h
  · ring

lemma square4 (b : ℤ) : b*b % 4 = 0 ∨ b*b % 4 = 1 := by
  have h : b*b = (b%2)*(b%2) + 4*((b/2)*(b/2) + (b/2)*(b%2)) := by
    linear_combination (b + b%2 + 2*(b/2)) * (Int.emod_add_mul_ediv b 2).symm
  rcases (show b%2 = 0 ∨ b%2 = 1 by omega) with e | e <;> rw [e] at h <;> omega

lemma qcrit (F : T) (m : ℤ) (hm : 0 < m) :
    (∃ (G : T) (t : ℤ), ∀ u v, qmap t m (quadMul F u v) =
      quadMul G (qmap t m u) (qmap t m v)) ↔
    m*m ∣ quadDisc F ∧ (quadDisc F / (m*m) % 4 = 0 ∨ quadDisc F / (m*m) % 4 = 1) := by
  constructor
  · rintro ⟨G,t,h⟩
    rw [qindex F G t m hm.ne' h, Int.mul_ediv_cancel_left _ (mul_ne_zero hm.ne' hm.ne')]
    refine ⟨dvd_mul_right _ _, ?_⟩
    have e : quadDisc G = G.2.1*G.2.1 - 4*(G.1*G.2.2) := by unfold quadDisc; ring
    rw [e]
    have := square4 G.2.1
    omega
  · rintro ⟨hd,hs⟩
    let d := quadDisc F / (m*m)
    let b := d % 4
    let G : T := (1,b,(b*b-d)/4)
    have g : quadDisc G = d := by
      change b = 0 ∨ b = 1 at hs
      have hb : b*b = b := by rcases hs with e | e <;> rw [e] <;> norm_num
      simp only [quadDisc, G, hb, mul_one]
      unfold b
      omega
    have eq : quadDisc F = m*m*quadDisc G := by rw [g]; exact (Int.mul_ediv_cancel' hd).symm
    let w := F.2.1 - m*G.2.1
    have e : w*w = 4*(F.1*F.2.2 - m*m*G.1*G.2.2) - 2*(m*G.2.1*w) := by
      unfold w
      unfold quadDisc at eq
      linear_combination eq
    have ew : (2 : ℤ) ∣ w*w := ⟨2*(F.1*F.2.2 - m*m*G.1*G.2.2) - m*G.2.1*w, by rw [e]; ring⟩
    have hw := (Int.prime_two.dvd_mul.mp ew).elim id id
    obtain ⟨z,hz⟩ := hw
    unfold w at hz
    exact ⟨G,-z,qhom F G _ _ eq (by omega)⟩

lemma qiso (F : T) (g : D) :
    let m := g.1*g.2.2.2-g.2.1*g.2.2.1
    quadDisc (actQuad F g) = m*m*quadDisc F ∧
    ((m = 1 ∨ m = -1) → ∃ φ ψ : Q → Q, φ (1,0) = (1,0) ∧
      (∀ u v, φ (quadMul (actQuad F g) u v) = quadMul F (φ u) (φ v)) ∧
      (∀ u, ψ (φ u) = u) ∧ (∀ u, φ (ψ u) = u)) := by
  obtain ⟨a,b,c⟩ := F
  obtain ⟨p,q,r,s⟩ := g
  intro m
  have h : quadDisc (actQuad (a,b,c) (p,q,r,s)) = m*m*quadDisc (a,b,c) := by
    simp only [quadDisc, actQuad, m]
    ring
  refine ⟨h, fun hm => ?_⟩
  let t := -(a*p*q+b*q*r+c*r*s)
  refine ⟨qmap t m, qmap (-m*t) m, by simp [qmap], qhom _ _ _ _ h ?_, ?_, ?_⟩
  · simp only [actQuad, t, m]
    ring
  all_goals
    rintro ⟨x,y⟩
    rcases hm with he | he <;> simp [qmap, he, add_assoc] <;> ring

def det (g : D) := g.1*g.2.2.2 - g.2.1*g.2.2.1

def Hess (F : D) : T :=
  let (a,b,c,d) := F
  (b*b-3*a*c,b*c-9*a*d,c*c-3*b*d)

lemma hd (F : D) : quadDisc (Hess F) = -3*cubicDisc F := by
  obtain ⟨a,b,c,d⟩ := F
  simp only [Hess, quadDisc, cubicDisc]
  ring

set_option maxHeartbeats 4000000 in
lemma trans (F g : D) :
    cubicDisc (actCubic F g) = det g*det g*det g*det g*det g*det g*cubicDisc F := by
  let H := actQuad (Hess F) g
  let m := det g
  have he : Hess (actCubic F g) = (m*m*H.1,m*m*H.2.1,m*m*H.2.2) := by
    obtain ⟨a,b,c,d⟩ := F
    obtain ⟨p,q,r,s⟩ := g
    simp only [H, m, det, Hess, actQuad, actCubic, Prod.mk.injEq]
    constructor
    · ring
    constructor <;> ring
  have h : quadDisc H = m*m*quadDisc (Hess F) := (qiso (Hess F) g).1
  apply mul_left_cancel₀ (show (-3 : ℤ) ≠ 0 by decide)
  rw [← hd, he]
  change quadDisc _ = -3*(m*m*m*m*m*m*cubicDisc F)
  rw [hd] at h
  simp only [quadDisc] at h ⊢
  linear_combination m^4 * h

def lin (g : D) (t z : ℤ) (u : T) : T :=
  (u.1+u.2.1*t+u.2.2*z,u.2.1*g.1+u.2.2*g.2.1,u.2.1*g.2.2.1+u.2.2*g.2.2.2)

def Hom (F G g : D) (t z : ℤ) :=
  ∀ u v, lin g t z (cubicMul F u v) = cubicMul G (lin g t z u) (lin g t z v)

lemma form (F : D) (u : T) : cubicPowerBasisDet F u = evalCubicForm F u.2.1 u.2.2 := by
  obtain ⟨a,b,c,d⟩ := F
  simp only [cubicPowerBasisDet, det3, cubicMul, evalCubicForm]
  ring

-- The determinant of the power basis transforms by the lattice determinant.
lemma transfer (F G g : D) (t z : ℤ) (h : Hom F G g t z) (x y : ℤ) :
    evalCubicForm (actCubic G g) x y = det g * evalCubicForm F x y := by
  let u : T := (0,x,y)
  have he : evalCubicForm (actCubic G g) x y =
      evalCubicForm G (lin g t z u).2.1 (lin g t z u).2.2 := by
    obtain ⟨a,b,c,d⟩ := G
    obtain ⟨p,q,r,s⟩ := g
    simp only [actCubic, evalCubicForm, lin, u]
    ring
  rw [he, ← form, show evalCubicForm F x y = cubicPowerBasisDet F u from (form F u).symm]
  unfold cubicPowerBasisDet
  rw [← h u u]
  simp only [det3, lin, det]
  ring

def sc (m : ℤ) (F : D) : D := (m*F.1,m*F.2.1,m*F.2.2.1,m*F.2.2.2)

lemma coeff (A F : D) (m : ℤ) (h : ∀ x y, evalCubicForm A x y = m*evalCubicForm F x y) :
    A = sc m F := by
  obtain ⟨a,b,c,d⟩ := A
  obtain ⟨p,q,r,s⟩ := F
  have h1 := h 1 0
  have h2 := h 0 1
  have h3 := h 1 1
  have h4 := h 1 (-1)
  simp only [evalCubicForm] at h1 h2 h3 h4
  simp only [sc, Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination h1
  · apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    linear_combination h3 - h4 - 2*h2
  · apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    linear_combination h3 + h4 - 2*h1
  · linear_combination h2

lemma cindex (F G g : D) (hm : det g ≠ 0) (he : actCubic G g = sc (det g) F) :
    cubicDisc F = det g * det g * cubicDisc G := by
  have h := trans G g
  rw [he] at h
  have hsc : cubicDisc (sc (det g) F) = det g ^ 4 * cubicDisc F := by
    obtain ⟨a,b,c,d⟩ := F
    simp only [sc, cubicDisc]
    ring
  rw [hsc] at h
  apply mul_left_cancel₀ (pow_ne_zero 4 hm)
  linear_combination h

def T₁ (F g : D) := (cubicActHom F g (0,1,0)).1
def T₂ (F g : D) := (cubicActHom F g (0,0,1)).1

lemma identify (F g : D) :
    cubicActHom F g = lin (sc (det g) g) (T₁ F g) (T₂ F g) := by
  obtain ⟨a,b,c,d⟩ := F
  obtain ⟨p,q,r,s⟩ := g
  funext u
  simp [T₁, T₂, cubicActHom, lin, sc, det]

set_option maxHeartbeats 6000000 in
lemma action (F g : D) :
    Hom (actCubic F g) F (sc (det g) g) (T₁ F g) (T₂ F g) := by
  unfold Hom
  rw [← identify]
  obtain ⟨a,b,c,d⟩ := F
  obtain ⟨p,q,r,s⟩ := g
  rintro ⟨u,v,w⟩ ⟨x,y,z⟩
  simp only [cubicActHom, actCubic, cubicMul, Prod.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> ring

lemma inv (g : D) (t z : ℤ) (h : det g = 1 ∨ det g = -1) :
    ∃ ψ : T → T, (∀ u, ψ (lin g t z u) = u) ∧ (∀ u, lin g t z (ψ u) = u) := by
  obtain ⟨p,q,r,s⟩ := g
  simp only [det] at h
  let m := p*s-q*r
  have e : m*m = 1 := by rcases h with h | h <;> simp [m,h]
  refine ⟨lin (m*s,-m*q,-m*r,m*p) (m*(r*z-s*t)) (m*(q*t-p*z)), ?_, ?_⟩
  all_goals
    rintro ⟨x,y,w⟩
    simp only [lin, Prod.mk.injEq]
    unfold m at *
    refine ⟨?_,?_,?_⟩
  · linear_combination -(y*t+w*z)*e
  · linear_combination y*e
  · linear_combination w*e
  · ring
  · linear_combination y*e
  · linear_combination w*e

-- The three product equations force m*g to divide g squared for g = gcd(m,t,z).
lemma divs (m t z a b c d X Y Z : ℤ) (hm : m ≠ 0)
    (ht : t*t = m*(m*X - b*t + a*z))
    (hu : t*z = m*(m*Y - c*t))
    (hz : z*z = m*(m*Z - d*t - c*z)) : m ∣ t ∧ m ∣ z := by
  let k : ℤ := Int.gcd t z
  let g : ℤ := Int.gcd m k
  have gm : g ∣ m := Int.gcd_dvd_left _ _
  have gk : g ∣ k := Int.gcd_dvd_right _ _
  have gt := gk.trans (show k ∣ t from Int.gcd_dvd_left _ _)
  have gz := gk.trans (show k ∣ z from Int.gcd_dvd_right _ _)
  have gn : g ≠ 0 := by
    intro e
    rw [e, zero_dvd_iff] at gm
    exact hm gm
  have comb (r : ℤ) (gr : g ∣ r) (tr : m*g ∣ t*r) (zr : m*g ∣ z*r) :
      m*g ∣ g*r := by
    have kr : m*g ∣ k*r := by
      rw [show k = _ from Int.gcd_eq_gcd_ab t z, add_mul, mul_right_comm t, mul_right_comm z]
      exact dvd_add (dvd_mul_of_dvd_left tr _) (dvd_mul_of_dvd_left zr _)
    conv_rhs => lhs; rw [show g = _ from Int.gcd_eq_gcd_ab m k]
    rw [add_mul, mul_right_comm m (Int.gcdA m k), mul_right_comm k]
    exact dvd_add (dvd_mul_of_dvd_left (mul_dvd_mul_left m gr) _) (dvd_mul_of_dvd_left kr _)
  have tt : m*g ∣ t*t := by
    rw [ht]
    exact mul_dvd_mul_left _ (dvd_add (dvd_sub (dvd_mul_of_dvd_left gm _)
      (dvd_mul_of_dvd_right gt _)) (dvd_mul_of_dvd_right gz _))
  have tz : m*g ∣ t*z := by
    rw [hu]
    exact mul_dvd_mul_left _ (dvd_sub (dvd_mul_of_dvd_left gm _) (dvd_mul_of_dvd_right gt _))
  have zz : m*g ∣ z*z := by
    rw [hz]
    exact mul_dvd_mul_left _ (dvd_sub (dvd_sub (dvd_mul_of_dvd_left gm _)
      (dvd_mul_of_dvd_right gt _)) (dvd_mul_of_dvd_right gz _))
  have gg := comb g dvd_rfl (by rw [mul_comm t]; exact comb t gt tt (by rw [mul_comm z]; exact tz))
    (by rw [mul_comm z]; exact comb z gz tz zz)
  have mg : m ∣ g := by
    obtain ⟨w,hw⟩ := gg
    exact ⟨w, mul_right_cancel₀ gn (by rw [hw]; ring)⟩
  exact ⟨mg.trans gt,mg.trans gz⟩

set_option maxHeartbeats 1000000 in
lemma divide (F G g : D) (m t z : ℤ) (hm : m ≠ 0)
    (h : Hom (sc m G) F (sc m g) t z) : ∃ x y, Hom G F g x y := by
  obtain ⟨A,B,C,D⟩ := F
  obtain ⟨a,b,c,d⟩ := G
  obtain ⟨p,q,r,s⟩ := g
  have ht := congrArg Prod.fst (h (0,1,0) (0,1,0))
  have hu := congrArg Prod.fst (h (0,1,0) (0,0,1))
  have hz := congrArg Prod.fst (h (0,0,1) (0,0,1))
  simp only [sc, sc, lin, cubicMul] at ht hu hz
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := divs m t z a b c d
    (2*A*D*p*r+B*D*r*r) (A*D*(p*s+r*q)+B*D*r*s-a*d)
    (2*A*D*q*s+B*D*s*s-b*d) hm
    (by linear_combination -ht) (by linear_combination -hu) (by linear_combination -hz)
  subst t
  subst z
  refine ⟨x,y,?_⟩
  rintro ⟨u,v,w⟩ ⟨i,j,k⟩
  have e := h (0,v,w) (0,j,k)
  simp only [sc, sc, lin, cubicMul, Prod.mk.injEq] at e ⊢
  refine ⟨?_,?_,?_⟩ <;> apply mul_left_cancel₀ (mul_ne_zero hm hm)
  · linear_combination e.1
  · linear_combination e.2.1
  · linear_combination e.2.2

lemma detLin (g : D) (t z : ℤ) :
    det3 (lin g t z (1,0,0)) (lin g t z (0,1,0)) (lin g t z (0,0,1)) = det g := by
  simp [det3, lin, det, mul_comm]

lemma detSc (g : D) : det (sc (det g) g) = det g * det g * det g := by
  simp only [sc,det]
  ring

lemma unitIff (a : ℤ) : (∃ k : ℤ, a*k = 1) ↔ a = 1 ∨ a = -1 := by
  constructor
  · rintro ⟨k,h⟩
    exact Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨k,h.symm⟩)
  · rintro (rfl | rfl)
    · exact ⟨1,by decide⟩
    · exact ⟨-1,by decide⟩

end Nak

open Nak

set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_mo_423530.main := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨qiso, qcrit, ?_, ?_⟩, ?_⟩
  · intro n F u v _
    refine ⟨ml n F u, ?_, fun k _ => mc n F u v k⟩
    intro k hk
    rw [mc, ml n F u k hk]
  · intro R Z I A N M ha hc hz hn hm hd hu hl n F x h hr
    letI : Zero R := ⟨Z⟩
    letI : One R := ⟨I⟩
    letI : Add R := ⟨A⟩
    letI : Neg R := ⟨N⟩
    letI : Mul R := ⟨M⟩
    letI : CommRing R := CommRing.ofMinimalAxioms ha hz
      (fun a => (hc (N a) a).trans (hn a)) hm hd hu hl
    exact realize x n F h hr
  · intro n F c hn
    refine ⟨?_, ?_, fun u v k _ => Nak.scale n F u v c k, ?_⟩
    · intro k _
      by_cases h : k = 0 <;> simp [scaleEmbed, nakagawaOne, basisVec, h]
    · intro u v k _
      by_cases h : k = 0 <;> simp [scaleEmbed, vecAdd, h, mul_add]
    · cases n with
      | zero => omega
      | succ n => exact Nak.diag n c
  · rintro ⟨a,b,c⟩ ⟨x,y⟩ ⟨u,v⟩ ⟨s,t⟩
    norm_num [nakagawaMul, sumNat, nakagawaBasisMul, basisVec, quadToForm,
      quadRingDisc, quadDisc, quadTrace, quadMul, Prod.mk.injEq]
    all_goals repeat' first | apply And.intro | ring1
  · rintro ⟨a,b,c,d⟩ ⟨x,y,z⟩ ⟨u,v,w⟩ ⟨s,t,r⟩
    norm_num [nakagawaMul, sumNat, nakagawaBasisMul, basisVec, cubicToForm,
      cubicRingDisc, cubicDisc, cubicTrace, det3, cubicMul, Prod.mk.injEq]
    all_goals repeat' first | apply And.intro | ring1
  · intro F G t m hm φ h
    have e := qindex F G t m hm h
    exact ⟨e,fun hs => hs.2 m ⟨quadDisc G,e⟩⟩
  · intro F G t p r z q s φ m hm h
    let g : Nak.D := (p,q,r,s)
    have eg : det g = m := by simp [det,g,m,mul_comm]
    have e := cindex F G g (by rw [eg]; exact hm) (coeff _ _ _ (transfer F G g t z h))
    rw [eg] at e
    exact ⟨e,fun hs => hs.2 m ⟨cubicDisc G,e⟩⟩
  · intro F g m
    rw [identify]
    refine ⟨Nak.trans F g, by simp [lin], action F g, ?_, ?_⟩
    · exact (detLin _ _ _).trans (detSc g)
    · intro h
      apply Nak.inv
      rw [detSc]
      change det g = 1 ∨ det g = -1 at h
      rcases h with e | e <;> simp [e]
  · intro F G g m hm he ha
    change det g = m at he
    subst m
    change actCubic F g = sc (det g) G at ha
    refine ⟨cindex G F g hm.ne' ha, ?_⟩
    have h := action F g
    rw [ha] at h
    obtain ⟨t,z,hz⟩ := Nak.divide F G g _ _ _ hm.ne' h
    refine ⟨t,z,?_⟩
    intro ψ
    exact ⟨by simp [ψ],hz,detLin g t z⟩
  · intro F x y z
    rw [form]
    exact ⟨rfl,unitIff _⟩
