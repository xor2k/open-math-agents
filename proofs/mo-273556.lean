import OMAStatements.S_mo_273556
import Mathlib

open OMA.S_mo_273556 Finset
noncomputable section
namespace Integration
variable {K M : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
variable (E : Module.End K M) (h : ∀ x : M, ∃ n : ℕ, (E ^ n) x = 0)
def w (u : K) (i : ℕ) := u ^ i / (i.factorial : K)

lemma step (u : K) (i : ℕ) : ((i : K) + 1) * w u (i+1) = u * w u i := by
  unfold w
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  have hi : (i : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  have hf : (i.factorial : K) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  field_simp

lemma shift (n : ℕ) (f : ℕ → M) (p : ℕ → K) (hf : f n = 0) :
    ∑ i ∈ range n, p (i+1) • (((i : K)+1) • f (i+1)) =
    ∑ i ∈ range n, p i • ((i : K) • f i) := by
  have e := sum_range_succ' (fun i => p i • ((i : K) • f i)) n
  rw [sum_range_succ] at e
  simpa [hf] using e.symm

lemma integrate (u : K) (d l : ℕ) (f : ℕ → ℕ → M)
    (hd : ∀ j, f d j = 0) (hl : ∀ i, f i l = 0)
    (recf : ∀ i j, u • E (f i j) =
      ((i : K)+1) • f (i+1) j + ((j : K)+1) • f i (j+1))
    (n : ℕ) (p : ℕ → K) (hp : ∀ k ≥ n, p k = 0) :
    ∑ i ∈ range d, ∑ j ∈ range l, p (i+j) • f i j =
    ∑ i ∈ range n, p i • (w u i • (E ^ i) (f 0 0)) := by
  induction n generalizing p with
  | zero => simp [fun k => hp k (Nat.zero_le k)]
  | succ n ih =>
    let q := fun i : ℕ => p (i+1) / ((i : K)+1)
    have hq : ∀ k ≥ n, q k = 0 := by
      intro k hk
      simp [q, hp _ (by omega : n+1 ≤ k+1)]
    have hr (i : ℕ) : p i = (if i = 0 then p 0 else 0) + p i / (i : K) * i := by
      by_cases hi : i = 0
      · simp [hi]
      · simp [hi, div_mul_cancel₀ _ (show (i : K) ≠ 0 by exact_mod_cast hi)]
    have base :
        (∑ i ∈ range d, ∑ j ∈ range l, (if i+j = 0 then p 0 else 0) • f i j) =
        p 0 • f 0 0 := by
      cases d with
      | zero => simp [hd]
      | succ d =>
        cases l with
        | zero => simp [hl]
        | succ l => simp [sum_range_succ', Nat.add_eq_zero_iff]
    have key :
        (∑ i ∈ range d, ∑ j ∈ range l, p (i+j) • f i j) =
        p 0 • f 0 0 + u • E (∑ i ∈ range d, ∑ j ∈ range l, q (i+j) • f i j) := by
      rw [← base]
      simp only [map_sum, map_smul, smul_sum]
      simp_rw [smul_comm u (q _), recf, smul_add, sum_add_distrib]
      rw [sum_comm (s := range d) (t := range l) (f := fun i j =>
        q (i+j) • (((i : K)+1) • f (i+1) j))]
      have s1 (j : ℕ) :
          ∑ i ∈ range d, q (i+j) • (((i : K)+1) • f (i+1) j) =
          ∑ i ∈ range d, (p (i+j) / ((i+j : ℕ) : K)) • ((i : K) • f i j) := by
        simpa [q, add_assoc, add_comm, add_left_comm] using
          shift d (fun i => f i j) (fun i => p (i+j) / ((i+j : ℕ) : K)) (hd j)
      have s2 (i : ℕ) :
          ∑ j ∈ range l, q (i+j) • (((j : K)+1) • f i (j+1)) =
          ∑ j ∈ range l, (p (i+j) / ((i+j : ℕ) : K)) • ((j : K) • f i j) := by
        simpa [q, ← Nat.add_assoc] using
          shift l (f i) (fun j => p (i+j) / ((i+j : ℕ) : K)) (hl i)
      simp_rw [s1, s2]
      rw [sum_comm (s := range l) (t := range d)]
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [← smul_add, ← add_smul, ← Nat.cast_add, smul_smul, ← add_smul, ← hr]
    rw [key, ih q hq, sum_range_succ', add_comm (p 0 • _)]
    simp only [w, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      Module.End.one_apply, one_smul, map_sum, map_smul, smul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [pow_succ' E, Module.End.mul_apply]
    simp only [smul_smul, q]
    congr 1
    change u * (p (i+1) / _ * w u i) = p (i+1) * w u (i+1)
    have hi : (i : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    field_simp
    linear_combination -p (i+1) * step u i

omit [CharZero K] in
lemma dies {x : M} {n : ℕ} (hx : (E ^ n) x = 0) (k : ℕ) (hk : n ≤ k) :
    (E ^ k) x = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, pow_add, Module.End.mul_apply, hx, map_zero]

include h
omit [CharZero K] in
lemma trunc (u : K) (x : M) (n : ℕ) (hx : (E ^ n) x = 0) :
    expLN E h u x = ∑ i ∈ range n, w u i • (E ^ i) x := by
  have aux (a b : ℕ) (ha : (E ^ a) x = 0) (hab : a ≤ b) :
      expTrunc E a u x = expTrunc E b u x := by
    refine sum_subset (range_mono hab) fun i _ hi => ?_
    rw [dies E ha i (by simpa using hi), smul_zero]
  unfold expLN
  rcases le_total (h x).choose n with h'|h'
  · exact aux _ _ (h x).choose_spec h'
  · exact (aux _ _ hx h').symm

lemma doubleSum (u : K) (d l : ℕ) (f : ℕ → ℕ → M)
    (hd : ∀ j, f d j = 0) (hl : ∀ i, f i l = 0)
    (recf : ∀ i j, u • E (f i j) =
      ((i : K)+1) • f (i+1) j + ((j : K)+1) • f i (j+1)) :
    expLN E h u (f 0 0) = ∑ i ∈ range d, ∑ j ∈ range l, f i j := by
  obtain ⟨a,ha⟩ := h (f 0 0)
  let n := a+d+l
  let p := fun i : ℕ => if i < n then (1 : K) else 0
  rw [trunc E h u _ n (dies E ha n (by unfold n; omega))]
  have e := integrate E u d l f hd hl recf n p (by intro k hk; simp [p, not_lt.mpr hk])
  refine Eq.trans ?_ (e.symm.trans ?_)
  · refine sum_congr rfl fun i hi => ?_
    simp [p, mem_range.mp hi]
  · refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    simp only [mem_range] at hi hj
    simp [p, show i+j < n by unfold n; omega]

lemma zeroExp (x : M) : expLN E h 0 x = x := by
  obtain ⟨n,hn⟩ := h x
  rw [trunc E h _ _ (n+1) (dies E hn _ (by omega)), sum_range_succ']
  simp [w]

def ex (u : K) : Module.End K M where
  toFun := expLN E h u
  map_add' x y := by
    obtain ⟨a,ha⟩ := h x
    obtain ⟨b,hb⟩ := h y
    have hx := dies E ha (a+b) (by omega)
    have hy := dies E hb (a+b) (by omega)
    rw [trunc E h u x _ hx, trunc E h u y _ hy,
      trunc E h u (x+y) (a+b) (by rw [map_add,hx,hy,add_zero])]
    simp [smul_add, sum_add_distrib]
  map_smul' c x := by
    obtain ⟨a,ha⟩ := h x
    rw [trunc E h u x _ ha, trunc E h u (c • x) a (by rw [map_smul,ha,smul_zero])]
    simp [smul_sum, smul_comm c]

lemma plus (u v : K) (x : M) :
    expLN E h (u+v) x = expLN E h u (expLN E h v x) := by
  obtain ⟨n,hn⟩ := h x
  let f := fun i j => w u i • w v j • (E ^ (i+j)) x
  have e := doubleSum E h (u+v) n n f
    (by intro j; simp [f, dies E hn (n+j) (by omega)])
    (by intro i; simp [f, dies E hn (i+n) (by omega)])
    (by
      intro i j
      dsimp [f]
      rw [show i+1+j = i+j+1 by omega, ← Nat.add_assoc, pow_succ', Module.End.mul_apply,
        map_smul, map_smul, add_smul, smul_comm ((j : K)+1) (w u i),
        smul_smul ((i : K)+1), smul_smul ((j : K)+1), step, step]
      simp only [smul_smul]
      ring_nf)
  have f0 : f 0 0 = x := by simp [f,w]
  rw [f0, sum_comm] at e
  change _ = ex E h u (expLN E h v x)
  rw [e, trunc E h v x n hn, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul]
  change _ = w v j • expLN E h u _
  rw [trunc E h u _ n (by rw [← Module.End.mul_apply, ← pow_add]; exact dies E hn _ (by omega)), smul_sum]
  exact sum_congr rfl fun i _ => by simp [f, pow_add, Module.End.mul_apply, smul_comm (w u i)]

lemma adj (X : Module.End K M) (d : ℕ) (hd : adPow E d X = 0) (u : K) (x : M) :
    expLN E h u (X (expLN E h (-u) x)) =
    ∑ i ∈ range d, w u i • adPow E i X x := by
  let y := expLN E h (-u) x
  obtain ⟨n,hn⟩ := h y
  let f := fun i j => w u i • w u j • adPow E i X ((E ^ j) y)
  have e := doubleSum E h u d n f (by intro j; simp [f,hd]) (by intro i; simp [f,hn])
    (by
      intro i j
      dsimp [f]
      rw [adPow, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
        pow_succ' E, Module.End.mul_apply, map_smul, map_smul,
        smul_comm ((j : K)+1) (w u i), smul_smul ((i : K)+1), smul_smul ((j : K)+1),
        step, step]
      simp only [smul_smul]
      module)
  have f0 : f 0 0 = X y := by simp [f,w,adPow]
  rw [f0] at e
  refine e.trans (sum_congr rfl fun i _ => ?_)
  have ey : expLN E h u y = x := by
    unfold y
    rw [← plus, add_neg_cancel, zeroExp]
  conv => rhs; rw [← ey, trunc E h u y n hn, map_sum, smul_sum]
  simp [f]

variable (τ : Kˣ →* (M ≃ₗ[K] M))
  (ht : ∀ (t : Kˣ) (x : M), τ t (E x) = (t : K) • E (τ t x))
include ht
lemma scale (t : Kˣ) (u : K) (x : M) :
    τ t (expLN E h u x) = expLN E h ((t : K)*u) (τ t x) := by
  have hp (i : ℕ) : τ t ((E ^ i) x) = (t : K)^i • (E ^ i) (τ t x) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ' E, Module.End.mul_apply, ht, ih, map_smul, smul_smul,
        pow_succ', Module.End.mul_apply]
  obtain ⟨n,hn⟩ := h x
  have hn' := hp n
  rw [hn,map_zero,eq_comm,smul_eq_zero] at hn'
  rw [trunc E h u _ n hn, trunc E h _ _ n (hn'.resolve_left (pow_ne_zero _ t.ne_zero)), map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,hp,smul_smul]
  unfold w
  rw [mul_pow]
  ring_nf

lemma product (b c : Kˣ × K) (x : M) :
    borelAct E h τ (borelMul b c) x = borelAct E h τ b (borelAct E h τ c x) := by
  simp only [borelAct,borelMul, map_mul, LinearEquiv.mul_apply, scale E h τ ht, plus]

lemma conj (X : Module.End K M) (r : ℤ) (d : ℕ)
    (hx : ∀ (t : Kˣ) (x : M), τ t (X x) = (t : K)^r • X (τ t x))
    (hd : adPow E d X = 0) (b : Kˣ × K) (x : M) :
    borelAct E h τ b (X (borelAct E h τ (borelInv b) x)) =
    (b.1 : K)^r • ∑ i ∈ range d, w b.2 i • adPow E i X x := by
  simp only [borelAct,borelInv,hx,scale E h τ ht, ← LinearEquiv.mul_apply, ← map_mul,
    mul_inv_cancel, map_one, ← mul_assoc, mul_neg,
    Units.mul_inv, neg_mul, one_mul]
  change ex E h b.2 (_ • _) = _
  rw [map_smul]
  exact congrArg _ (adj E h X d hd b.2 x)

end Integration
namespace Verma
open Integration Finsupp
variable {K : Type} [Field K] (m : ℤ)
lemma hs (n : ℕ) (c : K) :
    vermaH m (single n c) = single n ((2*(m : K)-2*n)*c) := by
  simp [vermaH]
lemma fs (n : ℕ) (c : K) :
    vermaF (single n c) = single (n+1) c := by simp [vermaF]
lemma ez (c : K) : vermaE m (single 0 c) = 0 := by simp [vermaE]
lemma es (n : ℕ) (c : K) :
    vermaE m (single (n+1) c) = single n (((n : K)+1)*(2*m-n)*c) := by
  simp [vermaE]

def diag (t : Kˣ) : Module.End K (ℕ →₀ K) :=
  linearCombination K (fun n : ℕ => single n ((t : K)^(m-(n : ℤ))))
lemma ds (t : Kˣ) (n : ℕ) (c : K) :
    diag m t (single n c) = single n ((t : K)^(m-(n : ℤ))*c) := by
  simp [diag, smul_single, mul_comm]
lemma dm (t s : Kˣ) (x : ℕ →₀ K) :
    diag m (t*s) x = diag m t (diag m s x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single n c => simp only [ds, Units.val_mul, mul_zpow, mul_assoc]
lemma do1 (x : ℕ →₀ K) : diag m 1 x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single n c => simp [ds]

def tor : Kˣ →* ((ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K)) where
  toFun t := { diag m t with
    invFun := diag m t⁻¹
    left_inv := fun x => by change diag m t⁻¹ (diag m t x) = x; rw [← dm, inv_mul_cancel, do1]
    right_inv := fun x => by change diag m t (diag m t⁻¹ x) = x; rw [← dm, mul_inv_cancel, do1] }
  map_one' := LinearEquiv.ext (do1 m)
  map_mul' t s := LinearEquiv.ext (dm m t s)

lemma ts (t : Kˣ) (n : ℕ) (c : K) :
    tor m t (single n c) = single n ((t : K)^(m-(n : ℤ))*c) := ds m t n c

lemma nil (x : ℕ →₀ K) : ∃ n : ℕ, (vermaE m ^ n) x = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b, by rw [map_add, dies _ ha _ (by omega), dies _ hb _ (by omega), add_zero]⟩
  | single n c =>
    induction n generalizing c with
    | zero => exact ⟨1, by rw [pow_one, ez]⟩
    | succ n ih =>
      obtain ⟨a,ha⟩ := ih (((n : K)+1)*(2*m-n)*c)
      exact ⟨a+1, by rw [pow_succ, Module.End.mul_apply, es, ha]⟩

lemma te (t : Kˣ) (x : ℕ →₀ K) :
    tor m t (vermaE m x) = (t : K) • vermaE m (tor m t x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy,smul_add]
  | single n c =>
    cases n with
    | zero => simp only [ez,ts,map_zero,smul_zero]
    | succ n =>
      rw [es,ts,ts,es,smul_single,smul_eq_mul]
      have e : (t : K)^(m-(n : ℤ)) = (t : K)*(t : K)^(m-((n+1 : ℕ) : ℤ)) := by
        conv => rhs; lhs; rw [← zpow_one (t : K)]
        rw [← zpow_add₀ t.ne_zero, show (1 : ℤ)+(m-((n+1 : ℕ) : ℤ)) = m-n by omega]
      rw [e]
      congr 1
      ring

lemma th (t : Kˣ) (x : ℕ →₀ K) :
    tor m t (vermaH m x) = (t : K)^(0 : ℤ) • vermaH m (tor m t x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp_all
  | single n c => simp only [hs,ts,zpow_zero,one_smul,mul_left_comm]

lemma tf (t : Kˣ) (x : ℕ →₀ K) :
    tor m t (vermaF x) = (t : K)^(-1 : ℤ) • vermaF (tor m t x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy,smul_add]
  | single n c =>
    rw [fs,ts,ts,fs,smul_single,smul_eq_mul,← mul_assoc,← zpow_add₀ t.ne_zero,
      show -1+(m-(n : ℤ)) = m-((n+1 : ℕ) : ℤ) by omega]

lemma he : vermaH (K := K) m * vermaE m - vermaE m * vermaH m = (2 : K) • vermaE m := by
  apply Finsupp.lhom_ext
  intro n c
  cases n <;>
    simp only [LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,hs,es,ez,
      map_zero,sub_zero,smul_zero,smul_single,smul_eq_mul,← single_sub,Nat.cast_succ]
  congr 1
  ring

lemma hf : vermaH (K := K) m * vermaF - vermaF * vermaH m = (-2 : K) • vermaF := by
  apply Finsupp.lhom_ext
  intro n c
  simp only [LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,hs,fs,
    smul_single,smul_eq_mul,← single_sub,Nat.cast_succ]
  congr 1
  ring

lemma ef : vermaE (K := K) m * vermaF - vermaF * vermaE m = vermaH m := by
  apply Finsupp.lhom_ext
  intro n c
  cases n <;>
    simp only [LinearMap.sub_apply,Module.End.mul_apply,hs,fs,ez,es,
      map_zero,sub_zero,← single_sub,Nat.cast_succ,Nat.cast_zero] <;> congr 1 <;> ring

lemma cas : vermaH (K := K) m * vermaH m + (2 : K) • vermaH m + (4 : K) • (vermaF * vermaE m) =
    (((4 * m * (m + 1) : ℤ) : K)) • (1 : Module.End K (ℕ →₀ K)) := by
  apply Finsupp.lhom_ext
  intro n c
  cases n <;>
    simp only [LinearMap.add_apply,Module.End.mul_apply,LinearMap.smul_apply,Module.End.one_apply,
      hs,fs,ez,es,map_zero,smul_zero,add_zero,smul_single,smul_eq_mul,← single_add,
      Nat.cast_succ,Nat.cast_zero,Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_ofNat] <;>
    congr 1 <;> ring

lemma coords (t : Kˣ) (x : ℕ →₀ K) :
    vermaE 0 x 0 = 0 ∧ vermaH 0 x 0 = 0 ∧ vermaF x 0 = 0 ∧ tor 0 t x 0 = x 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single n c =>
    cases n with
    | zero => rw [ez,hs,fs,ts]; simp
    | succ n =>
      rw [es,hs,fs,ts]
      cases n <;> simp

variable [CharZero K]
lemma quotient (b : Kˣ × K) (x : ℕ →₀ K) :
    borelAct (vermaE 0) (nil 0) (tor 0) b x 0 = x 0 := by
  let y := tor 0 b.1 x
  obtain ⟨n,hn⟩ := nil 0 y
  change expLN (vermaE 0) (nil 0) b.2 y 0 = _
  rw [trunc _ _ _ _ (n+1) (dies _ hn _ (by omega)), sum_range_succ', Finsupp.add_apply]
  have z (i : ℕ) : (vermaE 0 ^ (i+1)) y 0 = 0 := by
    rw [pow_succ', Module.End.mul_apply]
    exact (coords b.1 _).1
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.smul_apply,z,w]
  exact (coords b.1 x).2.2.2

lemma ah : adPow (vermaE (K := K) m) 1 (vermaH m) = (-2 : K) • vermaE m := by
  rw [adPow,adPow]
  apply LinearMap.ext
  intro x
  have e := LinearMap.congr_fun (he (K := K) m) x
  rw [LinearMap.sub_apply, LinearMap.smul_apply] at e ⊢
  rw [neg_smul, ← e, neg_sub]

lemma ah2 : adPow (vermaE (K := K) m) 2 (vermaH m) = 0 := by
  rw [adPow,ah,mul_smul_comm,smul_mul_assoc]; apply LinearMap.ext; intro y; rw [LinearMap.sub_apply,LinearMap.zero_apply,sub_self]

lemma af : adPow (vermaE (K := K) m) 2 vermaF = (-2 : K) • vermaE m := by
  rw [adPow,adPow,adPow,ef]
  exact ah m

end Verma
open Integration Verma

theorem OMA.solution : type_of% @OMA.S_mo_273556.main := by
  intro K _ _
  refine ⟨?_,?_,?_,?_⟩
  · intro M _ _ E h
    exact ⟨zeroExp E h, plus E h, fun u => map_add (ex E h u),
      fun u => map_smul (ex E h u), adj E h⟩
  · intro M _ _ E h τ ht
    refine ⟨?_, product E h τ ht, ?_⟩
    · intro x
      rw [borelAct, zeroExp]
      simp
    · intro X r d hx hd
      apply Integration.conj E h τ ht X r d _ hd
      intro t x
      simpa using hx t (τ t x)
  · intro m
    refine ⟨he m,hf m,ef m,cas m,nil m,tor m,?_,?_,?_,?_⟩
    · intro t n
      rw [ts,mul_one]
    · intro b x
      rw [Integration.conj _ _ _ (te m) _ 1 1
        (by simpa using (te (K := K) m)) (by rw [adPow,adPow]; apply LinearMap.ext; intro y; rw [LinearMap.sub_apply,LinearMap.zero_apply,sub_self])]
      simp [adPow,w]
    · intro b x
      rw [Integration.conj _ _ _ (te m) _ 0 2 (th m) (ah2 m)]
      rw [sum_range_succ,sum_range_one,ah]
      simp only [adPow,w,pow_zero,pow_one,zpow_zero,Nat.factorial_zero,Nat.factorial_one,
        Nat.cast_one,div_one,one_smul,LinearMap.smul_apply]
      module
    · intro b x
      rw [Integration.conj _ _ _ (te m) _ (-1) 3 (tf m)
        (by rw [adPow,af,mul_smul_comm,smul_mul_assoc]; apply LinearMap.ext; intro y; rw [LinearMap.sub_apply,LinearMap.zero_apply,sub_self])]
      rw [sum_range_succ,sum_range_succ,sum_range_one,af]
      simp only [adPow,ef,w,pow_zero,pow_one,zpow_neg_one,Units.val_inv_eq_inv_val,
        Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,div_one,one_smul,LinearMap.smul_apply]
      norm_num [Nat.factorial]
      module
  · refine ⟨nil 0, tor 0, ?_, ?_, ?_⟩
    · intro t n
      rw [ts,mul_one,zero_sub]
    · intro x hx
      obtain ⟨e,h,f,_⟩ := coords 1 x
      exact ⟨e,h,f,fun b => (Verma.quotient b x).trans hx⟩
    · intro b x
      obtain ⟨e,h,f,_⟩ := coords 1 x
      exact ⟨e,h,f,Verma.quotient b x⟩
