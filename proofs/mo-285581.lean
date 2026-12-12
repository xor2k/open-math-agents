import OMAStatements.S_mo_285581
import Mathlib

open scoped BigOperators
open Finset

namespace OMA.WeylProof

private def sumQ (n : ℕ) (f : ℕ → ℚ) : ℚ :=
  Nat.rec 0 (fun k a => a + f k) n

private theorem sumQ_eq (n : ℕ) (f : ℕ → ℚ) :
    sumQ n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumQ]
  | succ n ih =>
    change sumQ n f + f n = _
    rw [sum_range_succ, ih]

private def prodQ (n : ℕ) (f : ℕ → ℚ) : ℚ :=
  Nat.rec 1 (fun k acc => acc * f k) n

private def it {α : Type} (n : ℕ) (f : α → α) (v : α) : α :=
  Nat.rec v (fun _ a => f a) n

private abbrev Series := ℕ → ℚ
private abbrev End := Module.End ℚ Series
private abbrev Op := ℕ → ℕ → ℚ

private def X (F : Series) (n : ℕ) : ℚ :=
  match n with
  | 0 => 0
  | m + 1 => F m

private def D (F : Series) (n : ℕ) : ℚ := ((n + 1 : ℕ) : ℚ) * F (n + 1)

private def x : End where
  toFun := X
  map_add' F G := by ext n; cases n <;> simp [X]
  map_smul' c F := by ext n; cases n <;> simp [X]

private def dd : End where
  toFun := D
  map_add' F G := by ext n; simp [D, mul_add]
  map_smul' c F := by ext n; simp [D]; ring

private theorem dx : dd * x = x * dd + 1 := by
  ext F n
  cases n with
  | zero => change (1 : ℚ) * F 0 = 0 + F 0; ring
  | succ n =>
    change ((n + 1 + 1 : ℕ) : ℚ) * F (n + 1) =
      ((n + 1 : ℕ) : ℚ) * F (n + 1) + F (n + 1)
    push_cast
    ring

private theorem it_pow (L : End) (n : ℕ) (F : Series) :
    it n L F = (L ^ n) F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change L (it n L F) = _
    rw [ih, pow_succ', Module.End.mul_apply]

private theorem dx_pow (p : ℕ) :
    dd * x^p = x^p * dd + (p : ℚ) • x^(p-1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    cases p with
    | zero => simpa using dx
    | succ p =>
      rw [pow_succ' x (p+1), ← mul_assoc, dx, add_mul, one_mul, mul_assoc, ih,
        mul_add, mul_smul_comm]
      rw [← mul_assoc x (x^(p+1)) dd, ← pow_succ' x, ← pow_succ' x]
      change _ + (↑(p + 1) : ℚ) • x^(p+1) + x^(p+1) =
        _ + (↑(p + 1 + 1) : ℚ) • x^(p+1)
      push_cast
      simp only [add_smul, one_smul]
      abel

private def mono (i j : ℕ) : End := x^i * dd^j

private def falling (j p s : ℕ) : ℚ := ((j.choose s * p.descFactorial s : ℕ) : ℚ)

private theorem falling_zero (j p : ℕ) : falling j p 0 = 1 := by simp [falling]
private theorem falling_of_gt (j p s : ℕ) (h : j < s) : falling j p s = 0 := by
  simp [falling, Nat.choose_eq_zero_of_lt h]
private theorem falling_of_gt' (j p s : ℕ) (h : p < s) : falling j p s = 0 := by
  simp [falling, Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_eq_zero_of_lt h]
private theorem falling_succ (j p s : ℕ) :
    falling (j+1) p (s+1) = falling j p (s+1) + (↑(p-s) : ℚ) * falling j p s := by
  simp only [falling, Nat.choose_succ_succ, Nat.cast_mul, Nat.cast_add]
  rw [Nat.descFactorial_succ p s]
  push_cast
  ring

private theorem normal (j p : ℕ) :
    dd^j * x^p = ∑ s ∈ range (j+1), falling j p s • mono (p-s) (j-s) := by
  induction j with
  | zero => simp [falling_zero, mono]
  | succ j ih =>
    rw [pow_succ' dd j, mul_assoc, ih, mul_sum]
    have hn (s : ℕ) (hs : s ∈ range (j+1)) :
        dd * (falling j p s • mono (p-s) (j-s)) =
          falling j p s • mono (p-s) (j+1-s) +
          ((↑(p-s) : ℚ) * falling j p s) • mono (p-(s+1)) (j+1-(s+1)) := by
      have hh : j+1-s = (j-s)+1 := by have := mem_range.mp hs; omega
      simp only [mono, mul_smul_comm]
      rw [← mul_assoc dd, dx_pow, add_mul, smul_mul_assoc, mul_assoc (x^_),
        ← pow_succ' dd, smul_add, smul_smul, mul_comm (falling j p s), ← hh]
      rw [show p - s - 1 = p - (s + 1) by omega,
        show j + 1 - (s + 1) = j - s by omega]
    rw [sum_congr rfl hn, sum_add_distrib]
    let A (s : ℕ) := falling j p s • mono (p-s) (j+1-s)
    let B (s : ℕ) := ((↑(p-s) : ℚ) * falling j p s) • mono (p-(s+1)) (j+1-(s+1))
    change (∑ s ∈ range (j+1), A s) + (∑ s ∈ range (j+1), B s) = _
    have hz : A (j+1) = 0 := by simp [A, falling_of_gt _ _ _ (by omega : j < j+1)]
    have ha : (∑ s ∈ range (j+1), A s) = (∑ s ∈ range (j+1), A (s+1)) + A 0 := by
      calc
        _ = ∑ s ∈ range (j+2), A s := by rw [show j+2 = j+1+1 by omega, sum_range_succ A (j+1), hz, add_zero]
        _ = _ := sum_range_succ' _ _
    rw [ha, sum_range_succ' (fun s => falling (j+1) p s • mono (p-s) (j+1-s)),
      add_right_comm, ← sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro s hs
      simp only [A, B, falling_succ, add_smul]
    · simp [A, falling_zero]

private def tri (k : ℕ) : Finset (ℕ × ℕ) :=
  ((range (k+1)) ×ˢ (range (k+1))).filter (fun t => t.1+t.2 ≤ k)

private theorem mem_tri {k : ℕ} {t : ℕ × ℕ} :
    t ∈ tri k ↔ t.1+t.2 ≤ k := by
  simp only [tri, mem_filter, mem_product, mem_range]
  omega

private theorem sum_tri {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → ℕ → M) :
    (∑ t ∈ tri k, f t.1 t.2) = ∑ i ∈ range (k+1), ∑ j ∈ range (k+1-i), f i j := by
  rw [tri, sum_filter, sum_product _ _ (fun t => if t.1+t.2 ≤ k then f t.1 t.2 else 0)]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_range]
  omega

private def action (k : ℕ) (P : Op) : End :=
  ∑ t ∈ tri k, P t.1 t.2 • mono t.1 t.2

private def act (k : ℕ) (P : Op) (F : Series) (n : ℕ) : ℚ :=
  sumQ (k+1) (fun i => sumQ (k+1-i) (fun j => P i j * (it i X (it j D F)) n))

private theorem act_eq (k : ℕ) (P : Op) (F : Series) (n : ℕ) :
    act k P F n = action k P F n := by
  simp only [act, sumQ_eq, action, LinearMap.sum_apply, Finset.sum_apply,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mono, Module.End.mul_apply]
  rw [sum_tri k (fun i j => P i j * ((x^i) ((dd^j) F)) n)]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  change P i j * (it i x (it j dd F)) n = _
  rw [it_pow, it_pow]

private def mul (a b : ℕ) (P Q : Op) (u v : ℕ) : ℚ :=
  sumQ (a+1) (fun i =>
    sumQ (a+1-i) (fun j =>
      sumQ (j+1) (fun s =>
        if i ≤ u ∧ j ≤ v+s ∧ (u+s-i)+(v+s-j) ≤ b then
          ((s.factorial * j.choose s * (u+s-i).choose s : ℕ) : ℚ) *
            P i j * Q (u+s-i) (v+s-j)
        else 0)))

private def nz (k : ℕ) (P : Op) : Prop :=
  ∃ i j, i+j ≤ k ∧ P i j ≠ 0

private def loc (t z : ℕ × ℕ) (s : ℕ) : ℕ × ℕ :=
  (t.1 + (z.1-s), (t.2-s) + z.2)

private def piece (P Q : Op) (t z : ℕ × ℕ) (s : ℕ) : ℚ :=
  falling t.2 z.1 s * P t.1 t.2 * Q z.1 z.2

private theorem mul_eq (a b : ℕ) (P Q : Op) (y : ℕ × ℕ) :
    mul a b P Q y.1 y.2 =
      ∑ t ∈ tri a, ∑ s ∈ range (t.2+1), ∑ z ∈ tri b,
        if s ≤ z.1 ∧ loc t z s = y then piece P Q t z s else 0 := by
  simp only [mul, sumQ_eq]
  rw [sum_tri a (fun i j => ∑ s ∈ range (j+1), ∑ z ∈ tri b,
    if s ≤ z.1 ∧ loc (i,j) z s = y then piece P Q (i,j) z s else 0)]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro s hs
  have hsj : s ≤ j := by simpa using hs
  rcases y with ⟨u,v⟩
  let z : ℕ × ℕ := (u+s-i,v+s-j)
  have he (w : ℕ × ℕ) (hw : s ≤ w.1 ∧ loc (i,j) w s = (u,v)) :
      i ≤ u ∧ j ≤ v+s ∧ w = z := by
    rcases w with ⟨p,q⟩
    simp only [loc, Prod.mk.injEq] at hw
    refine ⟨by omega, by omega, Prod.ext ?_ ?_⟩ <;> dsimp [z] <;> omega
  by_cases h : i ≤ u ∧ j ≤ v+s ∧ (u+s-i)+(v+s-j) ≤ b
  · rw [if_pos h, sum_eq_single z]
    · have hz : s ≤ z.1 ∧ loc (i,j) z s = (u,v) := by
        dsimp [z, loc]
        refine ⟨by omega, Prod.ext ?_ ?_⟩ <;> dsimp <;> omega
      simp only [if_pos hz, piece, falling, z, Nat.descFactorial_eq_factorial_mul_choose]
      congr 2
      ac_rfl
    · intro w hw hne
      exact if_neg (fun hw' => hne (he w hw').2.2)
    · intro hn
      exact (hn (mem_tri.mpr h.2.2)).elim
  · rw [if_neg h]
    symm
    apply sum_eq_zero
    intro w hw
    apply if_neg
    intro hw'
    obtain ⟨hi,hj,rfl⟩ := he w hw'
    exact h ⟨hi,hj,mem_tri.mp hw⟩

private theorem filt (a b : ℕ) (P Q : Op) (u v : ℕ) (h : a+b < u+v) :
    mul a b P Q u v = 0 := by
  change mul a b P Q (u,v).1 (u,v).2 = 0
  rw [mul_eq]
  apply sum_eq_zero
  intro t ht
  apply sum_eq_zero
  intro s hs
  apply sum_eq_zero
  intro z hz
  apply if_neg
  rintro ⟨_, e⟩
  have h₁ := mem_tri.mp ht
  have h₂ := mem_tri.mp hz
  have h₃ := congrArg Prod.fst e
  have h₄ := congrArg Prod.snd e
  simp only [loc] at h₃ h₄
  omega

private theorem mono_mul (t z : ℕ × ℕ) :
    mono t.1 t.2 * mono z.1 z.2 =
      ∑ s ∈ range (t.2+1), falling t.2 z.1 s • mono (loc t z s).1 (loc t z s).2 := by
  unfold mono
  rw [mul_assoc, ← mul_assoc (dd^t.2), normal, sum_mul, mul_sum]
  apply sum_congr rfl
  intro s hs
  simp only [loc, smul_mul_assoc, mul_smul_comm, mono]
  rw [mul_assoc (x^(z.1-s)), ← pow_add, ← mul_assoc (x^t.1), ← pow_add]

private theorem action_mul (a b : ℕ) (P Q : Op) :
    action (a+b) (mul a b P Q) = action a P * action b Q := by
  unfold action
  simp_rw [mul_eq, sum_smul]
  rw [sum_comm]
  rw [sum_mul]
  apply sum_congr rfl
  intro t ht
  rw [mul_sum]
  simp_rw [smul_mul_assoc, mul_smul_comm, mono_mul, Finset.smul_sum, smul_smul]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  by_cases h : s ≤ z.1
  · have hm : loc t z s ∈ tri (a+b) := by
      have h₁ := mem_tri.mp ht
      have h₂ := mem_tri.mp hz
      apply mem_tri.mpr
      simp only [loc]
      omega
    simp only [h, true_and]
    rw [sum_eq_single_of_mem (loc t z s) hm]
    · simp [piece]
      congr 1
      ring
    · intro y hy hn
      simp [Ne.symm hn]
  · have hf := falling_of_gt' t.2 z.1 s (by omega)
    simp [h, hf]

private theorem action_comp (a b : ℕ) (P Q : Op) (F : Series) (n : ℕ) :
    act (a+b) (mul a b P Q) F n = act a P (act b Q F) n := by
  rw [act_eq, act_eq, action_mul, Module.End.mul_apply]
  rw [show act b Q F = action b Q F from funext (act_eq b Q F)]

private def deg (t : ℕ × ℕ) := t.1 + t.2

private theorem leading (k : ℕ) (P : Op) (h : nz k P) :
    ∃ t ∈ tri k, P t.1 t.2 ≠ 0 ∧
      ∀ z ∈ tri k, P z.1 z.2 ≠ 0 →
        deg z ≤ deg t ∧ (deg z = deg t → z.1 ≤ t.1) := by
  classical
  let S := (tri k).filter (fun t => P t.1 t.2 ≠ 0)
  obtain ⟨i,j,hij,hP⟩ := h
  have hn : S.Nonempty := ⟨(i,j), mem_filter.mpr ⟨mem_tri.mpr hij,hP⟩⟩
  obtain ⟨t,ht,htmax⟩ := exists_max_image S deg hn
  let U := S.filter (fun z => deg z = deg t)
  obtain ⟨v,hv,hvmax⟩ := exists_max_image U Prod.fst ⟨t,mem_filter.mpr ⟨ht,rfl⟩⟩
  obtain ⟨hvS,hvd⟩ := mem_filter.mp hv
  obtain ⟨hvT,hvP⟩ := mem_filter.mp hvS
  refine ⟨v,hvT,hvP,?_⟩
  intro z hz hP
  have hzS : z ∈ S := mem_filter.mpr ⟨hz,hP⟩
  exact ⟨hvd ▸ htmax z hzS, fun he => hvmax z (mem_filter.mpr ⟨hzS,he.trans hvd⟩)⟩

private theorem product_nz (a b : ℕ) (P Q : Op) (hp : nz a P) (hq : nz b Q) :
    nz (a+b) (mul a b P Q) := by
  obtain ⟨T,hT,hPT,hTm⟩ := leading a P hp
  obtain ⟨Z,hZ,hQZ,hZm⟩ := leading b Q hq
  let y := loc T Z 0
  have hy : y.1+y.2 ≤ a+b := by
    have := mem_tri.mp hT
    have := mem_tri.mp hZ
    simp [y, loc]
    omega
  refine ⟨y.1,y.2,hy,?_⟩
  rw [mul_eq]
  let term (t z : ℕ × ℕ) (s : ℕ) :=
    if s ≤ z.1 ∧ loc t z s = y then piece P Q t z s else 0
  change (∑ t ∈ tri a, ∑ s ∈ range (t.2+1), ∑ z ∈ tri b, term t z s) ≠ 0
  have hu (t z : ℕ × ℕ) (s : ℕ) (ht : t ∈ tri a) (hz : z ∈ tri b)
      (hs : s ∈ range (t.2+1)) (h : term t z s ≠ 0) : t = T ∧ s = 0 ∧ z = Z := by
    unfold term at h
    split at h
    next hc =>
      obtain ⟨hsz,he⟩ := hc
      have hsj := mem_range.mp hs
      have hp' : P t.1 t.2 ≠ 0 := by intro hh; simp [piece, hh] at h
      have hq' : Q z.1 z.2 ≠ 0 := by intro hh; simp [piece, hh] at h
      obtain ⟨htd,htf⟩ := hTm t ht hp'
      obtain ⟨hzd,hzf⟩ := hZm z hz hq'
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      simp only [loc,y,Nat.sub_zero] at h₁ h₂
      change t.1+(z.1-s) = T.1+Z.1 at h₁
      change t.2-s+z.2 = T.2+Z.2 at h₂
      unfold deg at htd hzd htf hzf
      have hs0 : s = 0 := by omega
      have htf' := htf (by omega)
      have hzf' := hzf (by omega)
      exact ⟨Prod.ext (by omega) (by omega),hs0,Prod.ext (by omega) (by omega)⟩
    next => contradiction
  rw [sum_eq_single_of_mem T hT]
  · have hs : 0 ∈ range (T.2+1) := by simp
    rw [sum_eq_single_of_mem 0 hs]
    · rw [sum_eq_single_of_mem Z hZ]
      · simp [term, y, piece, falling_zero, hPT, hQZ]
      · intro z hz hn
        by_contra hh
        exact hn (hu T z 0 hT hz hs hh).2.2
    · intro s hs' hn
      apply sum_eq_zero
      intro z hz
      by_contra hh
      exact hn (hu T z s hT hz hs' hh).2.1
  · intro t ht hn
    apply sum_eq_zero
    intro s hs
    apply sum_eq_zero
    intro z hz
    by_contra hh
    exact hn (hu t z s ht hz hs hh).1

private def dep (m : ℕ) (v : ℕ → Series) : Prop :=
  ∃ c : ℕ → ℚ, (∃ i, i < m ∧ c i ≠ 0) ∧
    ∀ n, sumQ m (fun i => c i * v i n) = 0

private def dim (k : ℕ) (F : Series) (B : ℕ) : Prop :=
  ∀ Ps : ℕ → Op, dep (B+1) (fun i => act k (Ps i) F)

private theorem shift (F : Series) (i n : ℕ) :
    it i X F n = if i ≤ n then F (n-i) else 0 := by
  induction i generalizing n with
  | zero => simp [it]
  | succ i ih =>
    cases n with
    | zero => simp [it, X]
    | succ n =>
      change it i X F n = _
      rw [ih]
      simp

private theorem indep (F : Series) (hF : ∃ n, F n ≠ 0) (k : ℕ) :
    ¬ dep (k+1) (fun i => it i X F) := by
  classical
  rintro ⟨c,hc,he⟩
  let i := Nat.find hc
  let n := Nat.find hF
  have hi := Nat.find_spec hc
  have hn := Nat.find_spec hF
  have hh := he (i+n)
  rw [sumQ_eq, sum_eq_single_of_mem i (mem_range.mpr hi.1)] at hh
  · change c i * it i X F (i+n) = 0 at hh
    rw [shift, if_pos (by omega), show i+n-i=n by omega] at hh
    exact (mul_ne_zero hi.2 hn) hh
  · intro j hj hji
    by_cases h : j < i
    · have hzero : c j = 0 := by
        by_contra! hne
        exact (Nat.find_min hc h) ⟨mem_range.mp hj,hne⟩
      simp [hzero]
    · change c j * it j X F (i+n) = 0
      rw [shift]
      split
      next hle =>
        have hzero : F (i+n-j) = 0 := by
          by_contra! hne
          exact (Nat.find_min hF (by omega)) hne
        simp [hzero]
      next => simp

private theorem dep_iff (m : ℕ) (v : ℕ → Series) :
    dep m v ↔ ¬ LinearIndependent ℚ (fun i : Fin m => v i) := by
  classical
  rw [Fintype.not_linearIndependent_iff]
  constructor
  · rintro ⟨c,⟨i,hi,hic⟩,hc⟩
    refine ⟨fun j => c j, ?_, ⟨⟨i,hi⟩,hic⟩⟩
    ext n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    change (∑ j : Fin m, c j * v j n) = 0
    rw [Fin.sum_univ_eq_sum_range (fun j => c j * v j n)]
    exact (sumQ_eq _ _).symm.trans (hc n)
  · rintro ⟨c,hc,i,hi⟩
    let C (j : ℕ) := if h : j < m then c ⟨j,h⟩ else 0
    refine ⟨C,⟨i,i.isLt,by simpa [C] using hi⟩,?_⟩
    intro n
    have he := congrFun hc n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
    rw [sumQ_eq, ← Fin.sum_univ_eq_sum_range]
    simpa [C] using he

private abbrev Coeff (k : ℕ) := ↥(tri k) → ℚ

private def extend {k : ℕ} (C : Coeff k) : Op :=
  fun i j => if h : (i,j) ∈ tri k then C ⟨(i,j),h⟩ else 0

private def restrict (k : ℕ) (P : Op) : Coeff k := fun t => P t.val.1 t.val.2

private theorem action_congr {k : ℕ} {P Q : Op} (h : restrict k P = restrict k Q) :
    action k P = action k Q := by
  apply sum_congr rfl
  intro t ht
  rw [show P t.1 t.2 = Q t.1 t.2 from congrFun h ⟨t,ht⟩]

private def evalOp (k : ℕ) (F : Series) : Op →ₗ[ℚ] Series where
  toFun P := action k P F
  map_add' P Q := by
    simp [action, Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' c P := by
    simp [action, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private theorem evalOp_apply (k : ℕ) (F : Series) (P : Op) :
    evalOp k F P = act k P F := (funext (act_eq k P F)).symm

private def ev (k : ℕ) (F : Series) : Coeff k →ₗ[ℚ] Series where
  toFun C := action k (extend C) F
  map_add' P Q := by
    have h : extend (P+Q) = extend P + extend Q := by
      ext i j
      by_cases hh : i+j ≤ k <;> simp [extend, mem_tri, hh]
    exact (congrArg (fun A => evalOp k F A) h).trans ((evalOp k F).map_add _ _)
  map_smul' c P := by
    have h : extend (c • P) = c • extend P := by
      ext i j
      by_cases hh : i+j ≤ k <;> simp [extend, mem_tri, hh]
    exact (congrArg (fun A => evalOp k F A) h).trans ((evalOp k F).map_smul _ _)

private theorem ev_restrict (k : ℕ) (F : Series) (P : Op) :
    ev k F (restrict k P) = act k P F := by
  change action k (extend (restrict k P)) F = _
  rw [action_congr (Q := P)]
  · exact (funext (act_eq k P F)).symm
  · ext t
    have ht := t.property
    change (if h : t.val ∈ tri k then P t.val.1 t.val.2 else 0) = _
    rw [dif_pos ht]
    rfl

private theorem dep_of_subspace (S : Submodule ℚ Series) [Module.Finite ℚ S]
    (B : ℕ) (hB : Module.finrank ℚ S ≤ B) (v : ℕ → Series)
    (hv : ∀ i, v i ∈ S) : dep (B+1) v := by
  let w (i : Fin (B+1)) : S := ⟨v i,hv i⟩
  have hn : ¬ LinearIndependent ℚ w := by
    intro h
    have hh := h.fintype_card_le_finrank
    simp at hh
    omega
  rw [Fintype.not_linearIndependent_iff] at hn
  obtain ⟨c,hc,hn⟩ := hn
  rw [dep_iff, Fintype.not_linearIndependent_iff]
  refine ⟨c, ?_, hn⟩
  have he := congrArg (fun y : S => (y : Series)) hc
  change S.subtype (∑ i, c i • w i) = S.subtype 0 at he
  simpa [w] using he

private theorem card_tri (k : ℕ) : (tri k).card = (k+1)*(k+2)/2 := by
  calc
    _ = ∑ t ∈ tri k, (fun (_ _ : ℕ) => (1 : ℕ)) t.1 t.2 := by simp
    _ = ∑ i ∈ range (k+1), (k+1-i) := by rw [sum_tri k (fun _ _ => (1 : ℕ))]; simp
    _ = ∑ i ∈ range (k+1), (i+1) := by
      calc
        _ = ∑ i ∈ range (k+1), (k+1-1-i+1) := by
          apply sum_congr rfl
          intro i hi
          have := mem_range.mp hi
          omega
        _ = _ := sum_range_reflect (fun i => i+1) (k+1)
    _ = ∑ i ∈ range (k+2), i := by
      rw [show k+2 = k+1+1 by omega, sum_range_succ' (fun i : ℕ => i)]
      simp
    _ = _ := by rw [sum_range_id]; congr 1; rw [Nat.mul_comm]; congr 1

private theorem rank_coeff (k : ℕ) : Module.finrank ℚ (Coeff k) = (k+1)*(k+2)/2 := by
  rw [Module.finrank_pi, Fintype.card_coe, card_tri]

private def rmul (a b : ℕ) (Q : Op) : Coeff a →ₗ[ℚ] Coeff (a+b) where
  toFun P := restrict (a+b) (mul a b (extend P) Q)
  map_add' P R := by
    ext y
    change mul a b (extend (P+R)) Q y.val.1 y.val.2 =
      mul a b (extend P) Q y.val.1 y.val.2 + mul a b (extend R) Q y.val.1 y.val.2
    simp only [mul_eq]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro s hs
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro z hz
    split
    · simp [piece, extend, ht]; ring
    · simp
  map_smul' c P := by
    ext y
    change mul a b (extend (c • P)) Q y.val.1 y.val.2 =
      c * mul a b (extend P) Q y.val.1 y.val.2
    simp only [mul_eq, Finset.mul_sum]
    apply sum_congr rfl
    intro t ht
    apply sum_congr rfl
    intro s hs
    apply sum_congr rfl
    intro z hz
    split
    · simp [piece, extend, ht]; ring
    · simp

private theorem rmul_inj (a b : ℕ) (Q : Op) (hQ : nz b Q) :
    Function.Injective (rmul a b Q) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro P hP
  ext t
  by_contra ht
  have ht' : P t ≠ 0 := ht
  have hNZ : nz a (extend P) :=
    ⟨t.val.1,t.val.2,mem_tri.mp t.property,by simpa [extend,t.property] using ht'⟩
  obtain ⟨i,j,hij,hm⟩ := product_nz a b (extend P) Q hNZ hQ
  exact hm (congrFun hP ⟨(i,j),mem_tri.mpr hij⟩)

private theorem annihilator (F : Series) (e : ℕ) (P : Op) (hP : nz e P)
    (hF : ∀ n, act e P F n = 0) (k : ℕ) (hek : e ≤ k) :
    dim k F ((k+1)*(k+2)/2 - (k-e+1)*(k-e+2)/2) := by
  let a := k-e
  have hak : a+e = k := by dsimp [a]; omega
  rw [← hak]
  have haa : a + e - e = a := by omega
  rw [haa]
  let L := ev (a+e) F
  let M := rmul a e P
  have hsub : M.range ≤ L.ker := by
    rintro _ ⟨C, rfl⟩
    rw [LinearMap.mem_ker]
    change ev (a+e) F (restrict (a+e) (mul a e (extend C) P)) = 0
    rw [ev_restrict]
    ext n
    rw [action_comp]
    have hact0 : act e P F = 0 := funext hF
    rw [hact0, act_eq, map_zero]
  have hk1 : Module.finrank ℚ M.range ≤ Module.finrank ℚ L.ker :=
    Submodule.finrank_mono hsub
  have hk2 : Module.finrank ℚ M.range = Module.finrank ℚ (Coeff a) :=
    LinearMap.finrank_range_of_inj (rmul_inj a e P hP)
  have hr := L.finrank_range_add_finrank_ker
  rw [rank_coeff] at hk2 hr
  intro Ps
  apply dep_of_subspace L.range
  · omega
  · intro i
    exact ⟨restrict (a+e) (Ps i), ev_restrict _ _ _⟩

private def rectangle (r d : ℕ) (P : Op) : Prop :=
  (∀ i j, d < i → P i j = 0) ∧ (∀ i j, r < j → P i j = 0) ∧
  ∃ i j, i ≤ d ∧ j ≤ r ∧ P i j ≠ 0

private theorem trade (F : Series) (r d B : ℕ) (hdim : dim (r+d) F B)
    (hB : B < (r+1)*(d+1)) :
    ∃ P : Op, rectangle r d P ∧ ∀ n, act (r+d) P F n = 0 := by
  let pt (i : ℕ) : ℕ × ℕ := (i/(r+1), i%(r+1))
  let Ps (i : ℕ) : Op := fun u v => if (u,v) = pt i then 1 else 0
  obtain ⟨c,⟨idx,hidx,hc⟩,he⟩ := hdim Ps
  let P : Op := ∑ i ∈ range (B+1), c i • Ps i
  have hp (i : ℕ) (hi : i ∈ range (B+1)) :
      (pt i).1 ≤ d ∧ (pt i).2 ≤ r := by
    have := mem_range.mp hi
    have hlt : i < (d+1)*(r+1) := by rw [Nat.mul_comm]; omega
    exact ⟨by
      have := (Nat.div_lt_iff_lt_mul (by omega : 0 < r+1)).mpr hlt
      dsimp [pt]
      omega, by
      have := Nat.mod_lt i (by omega : 0 < r+1)
      dsimp [pt]
      omega⟩
  have hp_inj : Function.Injective pt := by
    intro i j h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change i/(r+1) = j/(r+1) at h₁
    change i%(r+1) = j%(r+1) at h₂
    rw [← Nat.mod_add_div i (r+1), ← Nat.mod_add_div j (r+1), h₁, h₂]
  have hPe (u v : ℕ) : P u v = ∑ i ∈ range (B+1), c i * Ps i u v := by
    simp [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hout (u v : ℕ) (h : d < u ∨ r < v) : P u v = 0 := by
    rw [hPe]
    apply sum_eq_zero
    intro i hi
    have hh : (u,v) ≠ pt i := by
      intro h'
      have h₁ := congrArg Prod.fst h'
      have h₂ := congrArg Prod.snd h'
      obtain ⟨h₃,h₄⟩ := hp i hi
      change u = (pt i).1 at h₁
      change v = (pt i).2 at h₂
      omega
    simp [Ps,hh]
  refine ⟨P,⟨fun i j h => hout i j (.inl h),fun i j h => hout i j (.inr h),?_⟩,?_⟩
  · have hm := mem_range.mpr hidx
    obtain ⟨hr,hd⟩ := hp idx hm
    refine ⟨(pt idx).1,(pt idx).2,hr,hd,?_⟩
    rw [hPe, sum_eq_single_of_mem idx hm]
    · simp [Ps, hc]
    · intro i hi hn
      have hh : pt idx ≠ pt i := fun h => hn (hp_inj h).symm
      simpa only [Ps, Prod.mk.eta, if_neg hh, mul_zero]
  · intro n
    have hlin := congrFun (map_sum (evalOp (r+d) F) (fun i => c i • Ps i) (range (B+1))) n
    simp only [map_smul, evalOp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hlin
    rw [← sumQ_eq] at hlin
    exact hlin.trans (he n)

private theorem specialize (c c0 r : ℕ) (hc : c ≤ r) :
    let d := (c*r+c0)/(r+1-c)
    c*(r+d)+c0 < (r+1)*(d+1) := by
  dsimp only
  let m := r+1-c
  let d := (c*r+c0)/m
  change c*(r+d)+c0 < (r+1)*(d+1)
  have hm : 0 < m := by dsimp [m]; omega
  have hmr : m ≤ r+1 := Nat.sub_le _ _
  have hmod := Nat.mod_lt (c*r+c0) hm
  have he := Nat.mod_add_div (c*r+c0) m
  change (c*r+c0)%m + m*d = c*r+c0 at he
  have hc' : m+c = r+1 := by dsimp [m]; omega
  have hprod : m*d + c*d = (r+1)*d := by rw [← Nat.add_mul, hc']
  rw [Nat.mul_add c r d, Nat.mul_add (r+1) d 1, Nat.mul_one]
  omega

private theorem holonomic (F : Series) (h : ∃ c c0 : ℕ, ∀ k, dim k F (c*k+c0)) :
    ∃ e : ℕ, 1 ≤ e ∧ ∃ P : Op, (∀ i j, e < i+j → P i j = 0) ∧
      nz e P ∧ ∀ n, act e P F n = 0 := by
  obtain ⟨c,c0,h⟩ := h
  let r := 2*c+c0+1
  have hlt : c*(r+r)+c0 < (r+1)*(r+1) := by
    have h1 : 2*c+1 ≤ r+1 := by dsimp [r]; omega
    have h2 : c0 < r+1 := by dsimp [r]; omega
    nlinarith
  obtain ⟨P,⟨hi,hj,i,j,ih,jh,hP⟩,he⟩ := trade F r r _ (h _) hlt
  refine ⟨r+r,by dsimp [r]; omega,P,?_,⟨i,j,by omega,hP⟩,he⟩
  intro u v huv
  by_cases hu : r < u
  · exact hi u v hu
  · exact hj u v (by omega)

private theorem act_zero (P : Op) (F : Series) (n : ℕ) :
    act 0 P F n = P 0 0 * F n := by
  change 0 + (0 + P 0 0 * F n) = _
  simp

private theorem act_one (P : Op) (F : Series) (n : ℕ) :
    act 1 P F n = P 0 0 * F n + P 0 1 * D F n + P 1 0 * X F n := by
  change 0 + (0 + P 0 0 * F n + P 0 1 * D F n) + (0 + P 1 0 * X F n) = _
  simp

private theorem act_two (P : Op) (F : Series) (n : ℕ) :
    act 2 P F n = P 0 0 * F n + P 0 1 * D F n + P 0 2 * D (D F) n +
      (P 1 0 * X F n + P 1 1 * X (D F) n) + P 2 0 * X (X F) n := by
  change 0 + (0 + P 0 0 * F n + P 0 1 * D F n + P 0 2 * D (D F) n) +
    (0 + P 1 0 * X F n + P 1 1 * X (D F) n) + (0 + P 2 0 * X (X F) n) = _
  simp

private theorem exp_part :
    let expSeries : Series := fun n => 1 / ((Nat.factorial n : ℕ) : ℚ)
    let Pexp : Op := fun i j =>
      if i = 0 ∧ j = 1 then 1 else if i = 0 ∧ j = 0 then -1 else 0
    (∃ n, expSeries n ≠ 0) ∧
    (∀ n, act 1 Pexp expSeries n = 0) ∧
    (∀ k : ℕ, ¬ dep (k + 1) (fun idx => it idx X expSeries) ∧
              dim k expSeries (k + 1)) := by
  intro expSeries Pexp
  have hnz : ∃ n, expSeries n ≠ 0 := ⟨0, by simp [expSeries]⟩
  have hann : ∀ n, act 1 Pexp expSeries n = 0 := by
    intro n
    norm_num [act_one, Pexp, D]
    have hf : ((Nat.factorial (n + 1) : ℕ) : ℚ) =
        ((n + 1 : ℕ) : ℚ) * ((Nat.factorial n : ℕ) : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hn0 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hfn : ((Nat.factorial n : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    dsimp [expSeries]
    rw [hf]
    field_simp
    push_cast
    ring
  refine ⟨hnz, hann, fun k => ⟨indep expSeries hnz k, ?_⟩⟩
  cases k with
  | zero =>
    intro Ps
    by_cases h0 : Ps 0 0 0 = 0
    · refine ⟨fun i => if i = 0 then 1 else 0, ⟨0, by omega, by simp⟩, fun n => ?_⟩
      rw [sumQ_eq, sum_range_succ _ 1, sum_range_succ _ 0]
      simp [act_zero, h0]
    · refine ⟨fun i => if i = 0 then Ps 1 0 0 else if i = 1 then - Ps 0 0 0 else 0,
        ⟨1, by omega, by simp [h0]⟩, fun n => ?_⟩
      rw [sumQ_eq, sum_range_succ _ 1, sum_range_succ _ 0]
      norm_num [act_zero] <;> ring
  | succ k =>
    have hdim := annihilator expSeries 1 Pexp ⟨0, 1, by omega, by simp [Pexp]⟩ hann (k + 1) (by omega)
    have hcard : (k + 1 + 1) * (k + 1 + 2) / 2 - (k + 1 - 1 + 1) * (k + 1 - 1 + 2) / 2 = k + 1 + 1 := by
      have h1 : (k + 2) * (k + 3) = (k + 1) * (k + 2) + 2 * (k + 2) := by ring
      rw [show k + 1 - 1 + 1 = k + 1 by omega, show k + 1 - 1 + 2 = k + 2 by omega,
        show k + 1 + 1 = k + 2 by omega, show k + 2 + 1 = k + 3 by omega, h1]
      rw [Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
      omega
    rwa [hcard] at hdim

private theorem prodQ_const (d : ℕ) (c : ℚ) :
    prodQ d (fun _ => c) = c ^ d := by
  induction d with
  | zero => simp [prodQ]
  | succ d ih =>
    change prodQ d (fun _ => c) * c = _
    rw [ih, pow_succ]

private theorem alt_sign (k : ℕ) :
    (if (k + 1) % 2 = 0 then (1 : ℚ) else (-1 : ℚ)) = - ((-1 : ℚ) ^ k) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : (m + m + 1) % 2 = 1 := by omega
    rw [if_neg (by omega), show m + m = 2 * m by omega, pow_mul]
    norm_num
  · have h1 : (2 * m + 1 + 1) % 2 = 0 := by omega
    rw [if_pos h1, pow_succ, pow_mul]
    norm_num

private theorem egf_part (cG h : ℚ) (hcG : cG ≠ 0) :
    let G : ℚ → ℚ := fun _ => cG
    let f_coeff : ℕ → ℚ := fun d =>
      sumQ d (fun k0 =>
        (if (k0 + 1) % 2 = 0 then (1 : ℚ) else (-1 : ℚ)) *
          ((Nat.choose (d - 1) k0 : ℕ) : ℚ) *
          prodQ d (fun i0 => G ((((i0 + 1 : ℕ) : ℚ) - ((k0 + 1 : ℕ) : ℚ)) * h)))
    let F_egf : Series := fun d =>
      match d with
      | 0 => 0
      | d + 1 => f_coeff (d + 1) / ((Nat.factorial (d + 1) : ℕ) : ℚ)
    let P_egf : Op := fun i j =>
      if i = 1 ∧ j = 1 then 1 else if i = 0 ∧ j = 0 then -1 else 0
    f_coeff 1 = -cG ∧
    (∀ d : ℕ, 2 ≤ d → f_coeff d = 0) ∧
    (∃ n, F_egf n ≠ 0) ∧
    (∀ n, act 2 P_egf F_egf n = 0) := by
  intro G f_coeff F_egf P_egf
  have hf1 : f_coeff 1 = -cG := by
    change 0 + (-1 : ℚ) * 1 * (1 * cG) = -cG
    ring
  have hf2 : ∀ d : ℕ, 2 ≤ d → f_coeff d = 0 := by
    intro d hd
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
    dsimp [f_coeff]
    rw [sumQ_eq]
    change (∑ x ∈ range (m + 2),
      (if (x + 1) % 2 = 0 then (1 : ℚ) else -1) *
        ((m + 1).choose x : ℚ) * prodQ (m + 2) (fun _ => cG)) = 0
    simp only [prodQ_const, alt_sign]
    have hsum : (∑ x ∈ range (m + 2), (- (-1 : ℚ) ^ x * ((Nat.choose (m + 1) x : ℕ) : ℚ) * cG ^ (m + 2))) =
        (- cG ^ (m + 2)) * ∑ x ∈ range ((m + 1) + 1), (-1 : ℚ) ^ x * (1 : ℚ) ^ (m + 1 - x) * ((Nat.choose (m + 1) x : ℕ) : ℚ) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro k0 _
      ring
    rw [hsum, ← add_pow (-1 : ℚ) 1 (m + 1)]
    norm_num
  have hFnz : ∃ n, F_egf n ≠ 0 := by
    refine ⟨1, ?_⟩
    dsimp [F_egf]
    rw [hf1]
    simpa using neg_ne_zero.mpr hcG
  have hann : ∀ n, act 2 P_egf F_egf n = 0 := by
    intro n
    norm_num [act_two, P_egf]
    cases n with
    | zero =>
      simp [X, F_egf]
    | succ n =>
      cases n with
      | zero =>
        simp [X, D, F_egf, hf1]
      | succ n =>
        have h1 := hf2 (n + 2) (by omega)
        simp [X, D, F_egf, h1]
  exact ⟨hf1, hf2, hFnz, hann⟩

end OMA.WeylProof

theorem OMA.solution : type_of% @OMA.S_mo_285581.main := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro F n
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm (F n)]
    exact congrArg (fun L : OMA.WeylProof.End => L F n) OMA.WeylProof.dx
  · exact OMA.WeylProof.filt
  · exact OMA.WeylProof.action_comp
  · exact OMA.WeylProof.product_nz
  · exact OMA.WeylProof.indep
  · intro F e _ P hP hF k hek
    exact OMA.WeylProof.annihilator F e P hP hF k hek
  · exact OMA.WeylProof.holonomic
  · intro F c c0 hdim r d hlt
    obtain ⟨P, ⟨hi, hj, hn⟩, ha⟩ :=
      OMA.WeylProof.trade F r d (c * (r + d) + c0) (hdim (r + d)) hlt
    exact ⟨P, hi, hj, hn, ha⟩
  · intro F c c0 hdim r hr
    obtain ⟨P, ⟨hi, hj, hn⟩, ha⟩ :=
      OMA.WeylProof.trade F r ((c * r + c0) / (r + 1 - c)) _
        (hdim _) (OMA.WeylProof.specialize c c0 r hr)
    exact ⟨P, hi, hj, hn, ha⟩
  · intro F c c0 hdim d hd
    have hlt := OMA.WeylProof.specialize c c0 d hd
    dsimp only at hlt
    have hlt' : c * ((c * d + c0) / (d + 1 - c) + d) + c0 <
        ((c * d + c0) / (d + 1 - c) + 1) * (d + 1) := by
      rw [Nat.add_comm ((c * d + c0) / (d + 1 - c)) d,
        Nat.mul_comm ((c * d + c0) / (d + 1 - c) + 1) (d + 1)]
      exact hlt
    obtain ⟨P, ⟨hi, hj, hn⟩, ha⟩ :=
      OMA.WeylProof.trade F ((c * d + c0) / (d + 1 - c)) d _ (hdim _) hlt'
    exact ⟨P, hi, hj, hn, ha⟩
  · exact OMA.WeylProof.exp_part
  · exact OMA.WeylProof.egf_part
