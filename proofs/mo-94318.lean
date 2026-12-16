import OMAStatements.S_mo_94318
import Mathlib

open OMA.S_mo_94318
namespace Fan94318
open Finset

lemma sums (d : ℕ) (f : Fin d → ℤ) : sumFin d f = ∑ i, f i := by
  induction d with
  | zero => simp [sumFin]
  | succ d ih => rw [sumFin, ih, Fin.sum_univ_castSucc]; rfl

variable {p n : ℕ}

def mid (k : Fin p) : Fin (p+1+1) := k.succ.castSucc

lemma splitSum {A : Type} [AddCommMonoid A] (f : Fin (p+1+1) → A) :
    ∑ i, f i = f 0 + (∑ k : Fin p, f (mid k)) + f (Fin.last _) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  rfl

lemma rv (n : ℕ) (k : Fin p) :
    rayVec (p+1) n 0 k.castSucc = 0 ∧
    rayVec (p+1) n (Fin.last _) k.castSucc = -1 ∧
    ∀ j : Fin p, rayVec (p+1) n (mid j) k.castSucc = if j = k then 1 else 0 := by
  simp [rayVec, mid, Fin.ext_iff, ne_of_lt k.isLt]
  intro j
  split_ifs <;> omega

lemma rl (p n : ℕ) :
    rayVec (p+1) n 0 (Fin.last _) = -1 ∧
    rayVec (p+1) n (Fin.last _) (Fin.last _) = n ∧
    ∀ j : Fin p, rayVec (p+1) n (mid j) (Fin.last _) = 0 := by
  simp [rayVec, mid]
  intro j
  split_ifs <;> omega

lemma combination (n : ℕ) (c : Fin (p+1+1) → ℤ) :
    (∀ k : Fin p, sumFin _ (fun j => c j * rayVec (p+1) n j k.castSucc) =
      c (mid k) - c (Fin.last _)) ∧
    sumFin _ (fun j => c j * rayVec (p+1) n j (Fin.last _)) =
      -c 0 + c (Fin.last _) * n := by
  constructor
  · intro k
    simp [sums, splitSum, (rv n k).1, (rv n k).2.1, (rv n k).2.2, mul_ite, sub_eq_add_neg]
  · simp [sums, splitSum, (rl p n).1, (rl p n).2.1, (rl p n).2.2]

lemma pairing (n : ℕ) (u : Fin (p+1) → ℤ) :
    dotInt u (rayVec _ n 0) = -u (Fin.last _) ∧
    (∀ k : Fin p, dotInt u (rayVec _ n (mid k)) = u k.castSucc) ∧
    dotInt u (rayVec _ n (Fin.last _)) =
      -(∑ k : Fin p, u k.castSucc) + u (Fin.last _) * n := by
  have h (i j : Fin p) := (rv n i).2.2 j
  unfold dotInt
  simp only [sums, Fin.sum_univ_castSucc (n := p)]
  simp [fun i => (rv n i).1, fun i => (rv n i).2.1, h, (rl p n).1,
    (rl p n).2.1, (rl p n).2.2, mul_ite, sum_neg_distrib]

lemma classify (i : Fin (p+1+1)) :
    i = 0 ∨ i = Fin.last _ ∨ ∃ k : Fin p, i = mid k := by
  by_cases a : i.val = 0
  · exact .inl (Fin.ext a)
  by_cases b : i.val = p+1
  · exact .inr (.inl (Fin.ext b))
  exact .inr (.inr ⟨⟨i.val-1, by omega⟩, Fin.ext (by simp [mid]; omega)⟩)

lemma convex (i : Fin (p+1+1)) (hn : 1 ≤ n) :
    (∀ j, j ≠ i → dotInt (mCone _ n i) (rayVec _ n j) = coneDenom n i) ∧
    dotInt (mCone _ n i) (rayVec _ n i) < coneDenom n i := by
  let u := mCone (p+1) n i
  obtain ⟨a,b,c⟩ := pairing n u
  change (∀ j, j ≠ i → dotInt u (rayVec _ n j) = _) ∧ dotInt u _ < _
  rcases classify i with e | e | ⟨k,e⟩ <;> subst i
  · have l : u (Fin.last _) = ↑p + 1 := by simp [u,mCone]
    have t (j : Fin p) : u j.castSucc = n := by simp [u,mCone,ne_of_lt j.isLt]
    simp [l,t] at a b c
    constructor
    · intro j hj
      rcases classify j with rfl | rfl | ⟨q,rfl⟩
      · contradiction
      · rw [c]; simp [coneDenom]; ring
      · exact b q
    · rw [a]; simp [coneDenom]; omega
  · have l : u (Fin.last _) = -1 := by simp [u,mCone]
    have t (j : Fin p) : u j.castSucc = 1 := by simp [u,mCone,ne_of_lt j.isLt]
    simp [l,t] at a b c
    simp [coneDenom]
    constructor
    · intro j hj
      rcases classify j with rfl | rfl | ⟨q,rfl⟩
      · exact a
      · contradiction
      · exact b q
    · omega
  · have l : u (Fin.last _) = -1 := by simp [u,mCone,mid,ne_of_lt k.isLt]
    have t (j : Fin p) : u j.castSucc = 1 - (if j = k then (n : ℤ) + (p+1) else 0) := by
      simp [u,mCone,mid,ne_of_lt k.isLt,ne_of_lt j.isLt,Fin.ext_iff]
      split_ifs <;> omega
    simp [l,t,sum_sub_distrib] at a b c
    have e : coneDenom n (mid k) = 1 := by simp [coneDenom,mid]
    rw [e]
    constructor
    · intro j hj
      rcases classify j with rfl | rfl | ⟨q,rfl⟩
      · exact a
      · rw [c]; ring
      · simpa [show q ≠ k from fun h => hj (congrArg mid h)] using b q
    · rw [b]; simp; omega

lemma span (i : Fin (p+1+1)) (hi : i.val ≠ 0) (w : Fin (p+1) → ℤ) :
    InConeZSpan _ n i w := by
  have build (z : ℤ) :
      ∃ c : Fin (p+1+1) → ℤ, c (Fin.last _) = z ∧
      (∀ j : Fin p, c (mid j) = w j.castSucc + z) ∧
      ∀ k, sumFin _ (fun j => c j * rayVec _ n j k) = w k := by
    let c : Fin (p+1+1) → ℤ := Fin.lastCases z
      (Fin.cases (z*n - w (Fin.last _)) (fun j => w j.castSucc + z))
    refine ⟨c, by simp [c], by intro j; simp only [c,mid,Fin.lastCases_castSucc,Fin.cases_succ], ?_⟩
    intro k
    induction k using Fin.lastCases with
    | last =>
              rw [(combination n c).2]
              have h : c 0 = z*n - w (Fin.last _) := by
                change c (Fin.castSucc 0) = _
                simp only [c,Fin.lastCases_castSucc,Fin.cases_zero]
              rw [h]; simp [c]
    | cast j => rw [(combination n c).1]; simp only [c,mid,Fin.lastCases_castSucc,Fin.cases_succ,Fin.lastCases_last,add_sub_cancel_right]
  rcases classify i with rfl | rfl | ⟨j,rfl⟩
  · exact (hi rfl).elim
  · obtain ⟨c,h,_,g⟩ := build 0
    exact ⟨c,h,g⟩
  · obtain ⟨c,_,h,g⟩ := build (-w j.castSucc)
    exact ⟨c,by simp [h],g⟩

lemma blow (p n : ℕ) :
    InSigma0 (p+1) n (blowupRay _) ∧ NonZeroVec (blowupRay (p+1)) ∧
    scaledLogDiscrep (p+1) n (blowupRay _) = Int.ofNat (p+1) := by
  refine ⟨⟨fun k hk => ?_, fun k l hk hl => ?_⟩, ⟨Fin.last _, ?_⟩, ?_⟩
  · simp [blowupRay,hk]
  · simp [blowupRay,hl,show k.val ≠ p by omega]
  · simp [blowupRay]
  · rw [scaledLogDiscrep,dotInt,sums,Fin.sum_univ_castSucc]
    have h (j : Fin p) : blowupRay _ j.castSucc = 0 := by
      simp [blowupRay,ne_of_lt j.isLt]
    simp [h,mCone,show blowupRay (p+1) (Fin.last _) = 1 by simp [blowupRay]]

lemma bound (hn : 1 ≤ n) (w : Fin (p+1) → ℤ) (hw : InSigma0 _ n w)
    (nz : NonZeroVec w) :
    min (Int.ofNat n) (Int.ofNat (p+1)) ≤ scaledLogDiscrep _ n w ∧
    0 < scaledLogDiscrep _ n w := by
  let l := w (Fin.last _)
  have hl : 0 ≤ l := hw.1 _ rfl
  let f (k : Fin p) := (n : ℤ) * w k.castSucc + l
  have hf (k : Fin p) : 0 ≤ f k := hw.2 _ _ (Nat.succ_lt_succ k.isLt) rfl
  have eq : scaledLogDiscrep _ n w = (∑ k, f k) + l := by
    rw [scaledLogDiscrep,dotInt,sums,Fin.sum_univ_castSucc]
    have h (k : Fin p) : mCone (p+1) n 0 k.castSucc = n := by
      simp [mCone,ne_of_lt k.isLt]
    change (∑ k : Fin p, mCone (p+1) n 0 k.castSucc * w k.castSucc) +
      mCone (p+1) n 0 (Fin.last _) * l = _
    simp [h,f,sum_add_distrib,show mCone (p+1) n 0 (Fin.last _) = ↑p+1 by simp [mCone]]
    ring
  rw [eq]
  change min (n : ℤ) ((p+1 : ℕ) : ℤ) ≤ _ ∧ _
  have hs := sum_nonneg (s := univ) (fun i _ => hf i)
  by_cases big : (n : ℤ) ≤ l
  · omega
  have ge (i : Fin p) : l ≤ f i := by
    have := hf i
    unfold f at *
    by_cases h : w i.castSucc < 0
    · have h' : w i.castSucc ≤ -1 := by omega
      nlinarith
    · nlinarith
  by_cases pos : 0 < l
  · have h := sum_le_sum (s := univ) (fun i _ => ge i)
    simp at h
    have : (p : ℤ) ≤ ↑p*l := by nlinarith
    omega
  obtain ⟨i,hi⟩ := nz
  induction i using Fin.lastCases with
  | last => change l ≠ 0 at hi; omega
  | cast j =>
    have h := single_le_sum (f := f) (fun i _ => hf i) (mem_univ j)
    have g := ge j
    change (n : ℤ)*w j.castSucc + l ≤ ∑ i, f i at h
    unfold f at g
    have : 1 ≤ w j.castSucc := by
      by_contra! h'
      have : w j.castSucc ≤ -1 := by omega
      nlinarith
    have : (n : ℤ) ≤ ↑n*w j.castSucc := by nlinarith
    omega

abbrev ringD {R : Type} (D : CharZeroDomain R) : CommRing R :=
  letI : Zero R := ⟨D.zero⟩
  letI : One R := ⟨D.one⟩
  letI : Add R := ⟨D.add⟩
  letI : Neg R := ⟨D.neg⟩
  letI : Mul R := ⟨D.mul⟩
  CommRing.ofMinimalAxioms D.add_assoc D.zero_add
    (fun a => (D.add_comm _ _).trans (D.add_neg a)) D.mul_assoc D.mul_comm D.one_mul D.mul_add

variable {R : Type}

lemma dc [CommRing R] (k : ℕ) : domNatCast (0 : R) 1 (· + ·) k = ↑k := by
  induction k <;> simp_all [domNatCast]

lemma dp [CommRing R] (x : R) (k : ℕ) : domPow 1 (· * ·) x k = x^k := by
  induction k <;> simp_all [domPow,pow_succ]

lemma ds [CommRing R] (d : ℕ) (f : Fin d → R) :
    domSumFin 0 (· + ·) d f = ∑ i, f i := by
  induction d with
  | zero => simp [domSumFin]
  | succ d ih => rw [domSumFin, ih, Fin.sum_univ_castSucc]; rfl

lemma nd {A : Type} (L : List A) (h : NoDup L) : L.Nodup := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [NoDup] at h
    exact List.nodup_cons.mpr ⟨fun ha => h.1 a ha rfl, ih h.2⟩

open Polynomial

lemma count [CommRing R] [IsDomain R] {d : ℕ} (hn : 0 < n)
    (a : Fin d → R) (ha : ∀ i, a i ≠ 0) (b : R)
    (L : List (Fin d → R)) (hl : NoDup L)
    (hs : ∀ x ∈ L, ∀ j, x j = 0 ∨ a j * (x j)^n + b = 0) :
    L.length ≤ (n+1)^d := by
  classical
  let P (i : Fin d) : R[X] := C (a i) * X^n + C b
  have deg (i) : (P i).natDegree = n := by
    simp [P,natDegree_add_C,natDegree_C_mul (ha i)]
  let S (i) := insert (0 : R) (P i).roots.toFinset
  have sub : L.toFinset ⊆ Fintype.piFinset S := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    rcases hs x (List.mem_toFinset.mp hx) i with h | h
    · simp [S,h]
    have ne : P i ≠ 0 := by
      intro e
      have := deg i
      simp [e] at this
      omega
    exact mem_insert_of_mem (Multiset.mem_toFinset.mpr
      ((mem_roots ne).mpr (by simp [IsRoot,P,h])))
  rw [← List.toFinset_card_of_nodup (nd L hl)]
  apply (card_le_card sub).trans
  rw [Fintype.card_piFinset]
  calc
    _ ≤ ∏ _i : Fin d, (n+1) := by
      apply prod_le_prod'
      intro i _
      have h := (Multiset.toFinset_card_le (P i).roots).trans (P i).card_roots'
      rw [deg] at h
      exact (card_insert_le _ _).trans (Nat.add_le_add_right h 1)
    _ = _ := by simp

end Fan94318
open Fan94318

theorem OMA.solution : type_of% @OMA.S_mo_94318.main := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro d n hd hn
    cases d with
    | zero => omega
    | succ p =>
      have rel (k : Fin (p+1)) :
          Int.ofNat n * rayVec (p+1) n 0 k +
          sumFin (p+1) (fun j => rayVec (p+1) n j.succ k) = 0 := by
        have h := (combination (p := p) n (fun i => coneDenom n i))
        have e : sumFin _ (fun j => coneDenom n j * rayVec (p+1) n j k) = 0 := by
          induction k using Fin.lastCases with
          | last => rw [h.2]; simp [coneDenom]
          | cast j => rw [h.1]; simp [coneDenom,mid]
        rw [sums, Fin.sum_univ_succ] at e
        simpa [coneDenom,sums] using e
      refine ⟨rel,fun i => convex i hn,fun i hi w => span i hi w,?_⟩
      intro h2
      constructor
      · intro k
        have e := rel k
        change Int.ofNat n * blowupRay _ k =
          sumFin (p+1) (fun j => rayVec (p+1) n j.succ k)
        have g : rayVec (p+1) n 0 k = -blowupRay _ k := by
          simp [rayVec,blowupRay]; split <;> simp
        rw [g,mul_neg] at e
        omega
      · rintro ⟨c,hc,h⟩
        have e := h (Fin.last _)
        change c 0 = 0 at hc
        rw [(combination n c).2,hc] at e
        simp [blowupRay] at e
        have : (n : ℤ) ∣ 1 := ⟨c (Fin.last _), by rw [mul_comm]; exact e.symm⟩
        have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) this
        omega
  · intro d n hd hn
    cases d with
    | zero => omega
    | succ p =>
      obtain ⟨a,b,c⟩ := blow p n
      refine ⟨bound hn,⟨a,b,c⟩,?_,?_⟩
      · intro h
        have e := h _ a b
        rw [c] at e
        exact Int.ofNat_le.mp e
      · intro h w hw nz
        have e := (bound hn w hw nz).1
        rw [min_eq_left (show Int.ofNat n ≤ Int.ofNat (p+1) from Int.ofNat_le.mpr h)] at e
        exact e
  · intro d n hd hn
    constructor
    · intro α m h
      unfold weightedDeg at h
      have : m ≤ 1 := by nlinarith
      interval_cases m <;> simp_all <;> omega
    · cases d with
      | zero => omega
      | succ p => rw [(blow p n).2.2]; ring
  · exact ⟨⟨0,1,(· + ·),Neg.neg,(· * ·),inferInstance,add_assoc,add_comm,zero_add,
      add_neg_cancel,mul_assoc,mul_comm,one_mul,mul_add,
      fun _ _ h => mul_eq_zero.mp h,fun k hk => by rw [dc]; exact_mod_cast hk⟩⟩
  · intro R D d n hd hn
    letI := ringD D
    have cast (k : ℕ) : domNatCast D.zero D.one D.add k = (k : R) := dc k
    have pow (x : R) (k : ℕ) : domPow D.one D.mul x k = x^k := dp x k
    have nz (k : ℕ) (hk : k ≠ 0) : (k : R) ≠ 0 := by
      rw [← cast]; exact D.natCast_ne_zero k hk
    haveI : Nontrivial R := ⟨1,0,by simpa using nz 1 (by decide)⟩
    haveI : NoZeroDivisors R := ⟨fun {a b} => D.mul_eq_zero a b⟩
    haveI : IsDomain R := NoZeroDivisors.to_isDomain R
    let a (j : Fin d) : R := ↑((d+n)*(j.val+1))
    have ha (j) : a j ≠ 0 := nz _ (by positivity)
    have deriv (x : Fin d → R) (y : R) (j : Fin d) :
        partialX D d n x y j = (d : R)*y*x j^(d-1) + a j*x j^(d+n-1) := by
      rw [partialX,cast,cast,pow,pow]; rfl
    have z : D.zero = (0 : R) := rfl
    have o : D.one = (1 : R) := rfl
    have add (x y) : D.add x y = x+y := rfl
    have mul (x y) : D.mul x y = x*y := rfl
    have sum (m) (f : Fin m → R) : domSumFin D.zero D.add m f = ∑ i, f i := ds m f
    have h1 : d-1 ≠ 0 := by omega
    have h2 : d+n-1 ≠ 0 := by omega
    refine ⟨?_,⟨?_,?_⟩,?_,⟨by omega,by omega⟩,?_⟩
    · intro x hx j
      have e := hx.2.2 j
      rw [deriv,z] at e
      simp [ha j] at e
      exact e.1
    · simp only [antiCanF,fermatG,weightedH,sum,pow,mul,add]
      simp [z,o,show d ≠ 0 by omega,
        show d+n ≠ 0 by omega]
    · intro j
      rw [deriv,z]
      simp [h1,h2]
    · intro L hl hs
      refine count (by omega : 0 < n) a ha (d : R) L hl ?_
      intro x hx j
      have e := (hs x hx).2 j
      rw [deriv,o,z,show d+n-1 = d-1+n by omega,pow_add] at e
      have g : x j^(d-1) * (a j * x j^n + (d : R)) = 0 := by
        linear_combination e
      exact (mul_eq_zero.mp g).imp_left eq_zero_of_pow_eq_zero
    · intro _
      have neg : D.neg D.one = -(1 : R) := rfl
      have sign : (-1 : R)^(3+n) = 1 ∨ (-1 : R)^(3+n) = -1 := neg_one_pow_eq_or R _
      constructor
      · simp only [fermatG,sum,pow,Fin.sum_univ_succ,witness3,neg]
        norm_num [o,z]
      · have three : (3 : R) ≠ 0 := by simpa using nz 3 (by decide)
        simp only [weightedH,sum,pow,cast,mul,Fin.sum_univ_succ,witness3,neg]
        rcases sign with h | h <;>
          norm_num [o,z,h,
            show 3+n ≠ 0 by omega] <;> grind
