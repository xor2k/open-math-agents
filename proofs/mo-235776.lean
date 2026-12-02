import OMAStatements.S_mo_235776

open OMA.S_mo_235776

/-!
The proofs of the edge bound, four-neighbor criterion and witness, and Pell sequence
construction follow PEIWEIWU-AYS in PR 177671 of lefttosolve2/open-math-agents.
-/
noncomputable section
namespace HullLengths

open Finset Filter
open scoped Topology

/-- The positive solutions used here lie on x²+1=2y². -/
def pell : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | n+1 => let (x,y) := pell n; (3*x+4*y, 2*x+3*y)

abbrev X (n : ℕ) := (pell n).1
abbrev Y (n : ℕ) := (pell n).2

theorem nextX (n : ℕ) : X (n+1) = 3*X n + 4*Y n := rfl
theorem nextY (n : ℕ) : Y (n+1) = 2*X n + 3*Y n := rfl

theorem pos (n : ℕ) : 0 < X n ∧ 0 < Y n := by
  induction n with
  | zero => decide
  | succ n ih => rw [nextX,nextY]; omega

theorem monoX : StrictMono X := strictMono_nat_of_lt_succ fun n => by
  rw [nextX]; have := (pos n).2; omega

theorem pellEq (n : ℕ) : X n ^ 2 + 1 = 2 * Y n ^ 2 := by
  induction n with
  | zero => decide
  | succ n ih => rw [nextX,nextY]; nlinarith [ih]

theorem superInc (n : ℕ) : ∑ i ∈ range n, Y i < Y n := by
  induction n with
  | zero => decide
  | succ n ih => rw [sum_range_succ, nextY]; omega

theorem uniqueSum (N : ℕ) (s t : Finset ℕ) (hs : s ⊆ range N) (ht : t ⊆ range N)
    (eqn : ∑ i ∈ s, Y i = ∑ i ∈ t, Y i) : s = t := by
  induction N generalizing s t with
  | zero => simp_all
  | succ N ih =>
    have strip {a : Finset ℕ} (sub : a ⊆ range (N+1)) : a.erase N ⊆ range N := by
      intro j hj
      obtain ⟨ne,h⟩ := mem_erase.mp hj
      have := mem_range.mp (sub h)
      exact mem_range.mpr (by omega)
    have miss {a : Finset ℕ} (sub : a ⊆ range (N+1)) (absent : N ∉ a) : a ⊆ range N := by
      simpa [erase_eq_of_notMem absent] using strip sub
    have small {a : Finset ℕ} (sub : a ⊆ range N) : ∑ i ∈ a, Y i < Y N :=
      (sum_le_sum_of_subset_of_nonneg sub (by intros; omega)).trans_lt (superInc N)
    have large {a : Finset ℕ} (h : N ∈ a) : Y N ≤ ∑ i ∈ a, Y i :=
      single_le_sum (fun i _ => Nat.zero_le (Y i)) h
    by_cases h : N ∈ s <;> by_cases g : N ∈ t
    · have same : ∑ i ∈ s.erase N, Y i = ∑ i ∈ t.erase N, Y i := by
        have := sum_erase_add s Y h
        have := sum_erase_add t Y g
        omega
      have e := ih _ _ (strip hs) (strip ht) same
      simpa [insert_erase h, insert_erase g] using congrArg (insert N) e
    · have := large h; have := small (miss ht g); omega
    · have := small (miss hs h); have := large g; omega
    · exact ih s t (miss hs h) (miss ht g) eqn

def base (h : ℕ → ℝ) (e : ℝ) (i : ℕ) : Plane := (X i, e * h i)

def top : Plane := (0,1)

def label {n : ℕ} (h : ℕ → ℝ) (e : ℝ) : Option (Fin n) → Plane
  | none => top
  | some i => base h e i.val

/-- The two sums are over edges to the fixed off-axis vertex and over pairs of
baseline vertices, respectively. -/
def score {n : ℕ} (h : ℕ → ℝ) (e : ℝ) (S : Finset (Fin n))
    (T : Finset (Fin n × Fin n)) : ℝ :=
  (∑ i ∈ S, length top (base h e i.val)) +
    ∑ ij ∈ T, length (base h e ij.1.val) (base h e ij.2.val)

theorem topLength (h : ℕ → ℝ) (i : ℕ) :
    length top (base h 0 i) = (Y i : ℝ) * Real.sqrt 2 := by
  have h1 : (X i : ℝ)^2+1=2*(Y i : ℝ)^2 := by exact_mod_cast pellEq i
  simp [length,top,base,h1]
  exact mul_comm _ _

theorem innerLength (h : ℕ → ℝ) (i j : ℕ) :
    length (base h 0 i) (base h 0 j) = ((|(X i : ℤ) - X j| : ℤ) : ℝ) := by
  simp [length, base, Real.sqrt_sq_eq_abs]

theorem innerEven (h : ℕ → ℝ) (e : ℝ) (i j : ℕ) :
    length (base h (-e) i) (base h (-e) j) = length (base h e i) (base h e j) := by
  unfold length base
  congr 1
  dsimp
  ring

theorem weightInj {n : ℕ} (s t : Finset (Fin n))
    (e : ∑ i ∈ s, Y i.val = ∑ i ∈ t, Y i.val) : s=t := by
  let emb : Fin n ↪ ℕ := Fin.valEmbedding
  have sub (a : Finset (Fin n)) : a.map emb ⊆ range n := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact mem_range.mpr j.isLt
  have eqn := uniqueSum n _ _ (sub s) (sub t) (by simpa [emb, sum_map] using e)
  exact Finset.map_injective emb eqn

def innerWeight {n : ℕ} (t : Finset (Fin n × Fin n)) : ℤ :=
  ∑ ij ∈ t, |(X ij.1.val : ℤ) - X ij.2.val|

theorem scoreZero {n : ℕ} (h : ℕ → ℝ) (s : Finset (Fin n)) (t : Finset (Fin n × Fin n)) :
    score h 0 s t = ((∑ i ∈ s, Y i.val : ℕ) : ℝ) * Real.sqrt 2 + (innerWeight t : ℝ) := by
  simp [score,topLength,innerLength,innerWeight,Finset.sum_mul]

theorem coeffUnique (a b c d : ℤ)
    (h : (a:ℝ)*Real.sqrt 2 + c = (b:ℝ)*Real.sqrt 2 + d) : a = b := by
  by_contra ne
  have den : (a:ℝ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
  apply irrational_sqrt_two
  refine ⟨((d:ℚ)-c)/((a:ℚ)-b), ?_⟩
  push_cast
  apply (div_eq_iff den).mpr
  linarith

theorem sameTop {n : ℕ} (h : ℕ → ℝ) (s s' : Finset (Fin n)) (t t' : Finset (Fin n × Fin n))
    (eqn : score h 0 s t = score h 0 s' t') : s = s' := by
  rw [scoreZero,scoreZero] at eqn
  apply weightInj
  exact_mod_cast coeffUnique (∑ i ∈ s, Y i.val : ℕ) (∑ i ∈ s', Y i.val : ℕ)
    (innerWeight t) (innerWeight t') (by exact_mod_cast eqn)

theorem continuousScore {n : ℕ} (h : ℕ → ℝ) (s : Finset (Fin n)) (t : Finset (Fin n × Fin n)) :
    Continuous (fun e => score h e s t) := by
  unfold score length top base
  dsimp
  fun_prop

def comparisons {n : ℕ} (h : ℕ → ℝ) (e : ℝ) :=
  ∀ (s s' : Finset (Fin n)) (t t' : Finset (Fin n × Fin n)),
    score h e s t ≤ score h e s' t' ↔ score h (-e) s t ≤ score h (-e) s' t'

/-- Strict comparisons persist by continuity. In a tie at the horizontal
configuration the two sums have the same edges to the off-axis point, and the
other lengths are even in the perturbation parameter. -/
theorem stable {n : ℕ} (h : ℕ → ℝ) : ∀ᶠ e in 𝓝 0, comparisons (n:=n) h e := by
  unfold comparisons
  simp only [Filter.eventually_all]
  intro s s' t t'
  by_cases he : score h 0 s t = score h 0 s' t'
  · obtain rfl := sameTop h s s' t t' he
    exact Filter.Eventually.of_forall fun e => by simp [score,innerEven]
  · have track (a b : Finset (Fin n)) (u v : Finset (Fin n × Fin n))
        (lt : score h 0 a u < score h 0 b v) :
        ∀ᶠ e in 𝓝 0, score h e a u < score h e b v ∧ score h (-e) a u < score h (-e) b v := by
      have ev : ∀ᶠ e in 𝓝 0, score h e a u < score h e b v := (isOpen_lt (continuousScore h a u) (continuousScore h b v)).mem_nhds lt
      have neg : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_neg.continuousAt (x:= (0:ℝ))).tendsto
      exact ev.and (neg.eventually ev)
    rcases lt_or_gt_of_ne he with hlt|hgt
    · filter_upwards [track _ _ _ _ hlt] with e he using iff_of_true he.1.le he.2.le
    · filter_upwards [track _ _ _ _ hgt] with e he using iff_of_false (not_le.mpr he.1) (not_le.mpr he.2)

def height (last i : ℕ) : ℝ := ((X i : ℝ) - X 0)*((X i : ℝ) - X last)

theorem curveDet (last : ℕ) (e : ℝ) (i j k : ℕ) :
    det (base (height last) e i) (base (height last) e j) (base (height last) e k) =
    e * ((X j : ℝ)-X i) * ((X k : ℝ)-X i) * ((X k : ℝ)-X j) := by
  unfold det base height
  dsimp
  ring

theorem nonzeroX {n : ℕ} {i j : Fin n} (h : i ≠ j) : (X i.val : ℝ) - X j.val ≠ 0 := by
  apply sub_ne_zero.mpr
  exact_mod_cast fun eqn => h (Fin.ext (monoX.injective eqn))

theorem generalNear {n : ℕ} (last : ℕ) : ∀ᶠ e in 𝓝 (0:ℝ), e ≠ 0 →
    general (label (n:=n) (height last) e) := by
  have topEvent (i j : Fin n) (ne : i ≠ j) : ∀ᶠ e in 𝓝 (0:ℝ),
      det top (base (height last) e i.val) (base (height last) e j.val) ≠ 0 := by
    have ct : Continuous (fun e => det top (base (height last) e i.val) (base (height last) e j.val)) := by
      unfold det top base
      dsimp
      fun_prop
    apply (isOpen_ne_fun ct continuous_const).mem_nhds
    simpa [det,top,base,sub_eq_add_neg,add_comm] using nonzeroX (Ne.symm ne)
  have allTop : ∀ᶠ e in 𝓝 (0:ℝ), ∀ i j : Fin n, i ≠ j →
      det top (base (height last) e i.val) (base (height last) e j.val) ≠ 0 := by
    simp only [Filter.eventually_all]
    exact topEvent
  filter_upwards [allTop] with e he
  intro hne i j k hij hjk hik
  have cycle (p q r : Plane) : det p q r = det q r p := by unfold det; ring
  cases i <;> cases j <;> cases k <;> simp_all only [ne_eq,not_true_eq_false,Option.some.injEq,label]
  · apply he; assumption
  · rename_i i k
    exact he k i (Ne.symm hik)
  · rename_i i j
    exact (cycle top (base _ e i.val) (base _ e j.val)).symm.trans_ne (he i j hij)
  · rw [curveDet]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hne (nonzeroX (Ne.symm hij))) (nonzeroX (Ne.symm hik))) (nonzeroX (Ne.symm hjk))

theorem chordSwitch (k : ℕ) {e : ℝ} (he : 0 < e) :
    let n := k+3
    let a : Option (Fin n) := some 0
    let b : Option (Fin n) := some (Fin.last (k+2))
    supported (label (height (k+2)) (-e)) a b ∧ ¬ supported (label (height (k+2)) e) a b := by
  dsimp only
  have dx : (0:ℝ) < (X (k+2) : ℝ) - X 0 := sub_pos.mpr (by exact_mod_cast monoX (show 0 < k+2 by omega))
  have chord (z : ℝ) (p : Plane) : det (base (height (k+2)) z 0) (base (height (k+2)) z (k+2)) p =
      ((X (k+2) : ℝ)-X 0)*p.2 := by simp [det,base,height]
  constructor
  · left
    intro v
    cases v with
    | none => simpa [label,chord,top] using dx.le
    | some i =>
      change 0 ≤ det (base _ _ 0) (base _ _ (k+2)) (base _ _ i.val)
      rw [chord]
      have lo : (X 0 : ℝ) ≤ X i.val := by exact_mod_cast monoX.monotone (Nat.zero_le i.val)
      have hi : (X i.val : ℝ) ≤ X (k+2) := by exact_mod_cast monoX.monotone (show i.val ≤ k+2 by omega)
      exact mul_nonneg dx.le (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr he.le)
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lo) (sub_nonpos.mpr hi)))
  · rintro (allPos|allNeg)
    · have h := allPos (some (⟨1,by omega⟩ : Fin (k+3)))
      change 0 ≤ det (base _ _ 0) (base _ _ (k+2)) (base _ _ 1) at h
      rw [chord] at h
      have lo : (X 0:ℝ) < X 1 := by exact_mod_cast monoX (show 0 < 1 by decide)
      have hi : (X 1:ℝ) < X (k+2) := by exact_mod_cast monoX (show 1 < k+2 by omega)
      exact (not_le.mpr (mul_neg_of_pos_of_neg dx (mul_neg_of_pos_of_neg he
        (mul_neg_of_pos_of_neg (sub_pos.mpr lo) (sub_neg.mpr hi))))) h
    · have h := allNeg none
      change det (base _ _ 0) (base _ _ (k+2)) top ≤ 0 at h
      simp [chord,top,not_le.mpr dx] at h

theorem counterexamples (k : ℕ) : ∃ e : ℝ, 0 < e ∧
    comparisons (n:=k+3) (height (k+2)) e ∧
    general (label (n:=k+3) (height (k+2)) e) ∧ general (label (n:=k+3) (height (k+2)) (-e)) ∧
    supported (label (height (k+2)) (-e)) (some (0 : Fin (k+3))) (some (Fin.last (k+2))) ∧
    ¬ supported (label (height (k+2)) e) (some (0 : Fin (k+3))) (some (Fin.last (k+2))) := by
  have g := generalNear (n:=k+3) (k+2)
  have neg : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x:= (0:ℝ))).tendsto
  have both := (stable (n:=k+3) (height (k+2))).and (g.and (neg.eventually g))
  obtain ⟨r,hr,mem⟩ := Metric.mem_nhds_iff.mp both
  have he : 0 < r/2 := by positivity
  have hit := mem (show r/2 ∈ Metric.ball (0:ℝ) r by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos he]; linarith)
  exact ⟨r/2,he,hit.1,hit.2.1 he.ne',hit.2.2 (neg_ne_zero.mpr he.ne'),chordSwitch k he⟩

theorem asScore {n : ℕ} (h : ℕ → ℝ) (e : ℝ) (a : Finset (Edge n)) :
    (∑ i ∈ a, edgeLength (label h e) i) =
    score h e a.toLeft (a.toRight.map (Function.Embedding.subtype _)) := by
  rw [sum_sum_eq_sum_toLeft_add_sum_toRight]
  simp [score,sum_map,edgeLength,label]

theorem injectiveLabel {n : ℕ} (h : ℕ → ℝ) (e : ℝ) :
    Function.Injective (label (n:=n) h e) := by
  intro i j hp
  have hx := congrArg Prod.fst hp
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      change (0:ℝ) = X j.val at hx
      exact ((show (0:ℝ) < X j.val by exact_mod_cast (pos j.val).1).ne hx).elim
  | some i =>
    cases j with
    | none =>
      change (X i.val:ℝ) = 0 at hx
      exact ((show (0:ℝ) < X i.val by exact_mod_cast (pos i.val).1).ne' hx).elim
    | some j =>
      change (X i.val:ℝ) = X j.val at hx
      exact congrArg some (Fin.ext (monoX.injective (by exact_mod_cast hx)))

/-- No predicate of the ordered edge-subset sums can decide whether the fixed chord is
a hull edge for all general-position configurations on k+4 distinct labeled points. -/
theorem noDetector (k : ℕ) :
    ¬ ∃ D : (Finset (Edge (k+3)) → Finset (Edge (k+3)) → Prop) → Prop,
      ∀ p : Option (Fin (k+3)) → Plane, Function.Injective p → general p →
        (D (observe p) ↔ supported p (some 0) (some (Fin.last (k+2)))) := by
  rintro ⟨D,hD⟩
  obtain ⟨e,_,cmp,gp,gm,yes,no⟩ := counterexamples k
  let p := label (n:=k+3) (height (k+2)) e
  let q := label (n:=k+3) (height (k+2)) (-e)
  have eqObs : observe p = observe q := by
    funext a b
    apply propext
    simpa only [p,q,observe,asScore] using
      cmp a.toLeft b.toLeft (a.toRight.map (Function.Embedding.subtype _))
        (b.toRight.map (Function.Embedding.subtype _))
  have hdq := (hD q (injectiveLabel _ _) gm).mpr yes
  exact no ((hD p (injectiveLabel _ _) gp).mp (eqObs ▸ hdq))

/-- The squared norm in the basis of two unit vectors at sixty degrees. -/
def wedge (a b : ℝ) := a^2 + a*b + b^2

theorem wedgeClose (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    wedge (a-c) (b-d) ≤ wedge a b ∨ wedge (a-c) (b-d) ≤ wedge c d := by
  unfold wedge
  rcases le_total (a+b) (c+d) with h | h
  · right; nlinarith [mul_nonneg (add_nonneg ha hb) (sub_nonneg.mpr h),
      mul_nonneg ha hb,mul_nonneg ha hc,mul_nonneg hb hd]
  · left; nlinarith [mul_nonneg (add_nonneg hc hd) (sub_nonneg.mpr h),
      mul_nonneg hc hd,mul_nonneg ha hc,mul_nonneg hb hd]

def sector (x z : ℝ) : Fin 3 := if z ≤ x then 0 else if z ≤ -x then 2 else 1

theorem sectorClose {x z u t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) (hs : sector x z = sector u t) :
    (x-u)^2+3*(z-t)^2 ≤ x^2+3*z^2 ∨ (x-u)^2+3*(z-t)^2 ≤ u^2+3*t^2 := by
  unfold sector at hs
  split_ifs at hs with h1 h2 h3 h4 h5 h6 <;> try solve | exfalso; revert hs; decide
  all_goals first
    | have hw := wedgeClose (x-z) (2*z) (u-t) (2*t) (by linarith) (by linarith) (by linarith) (by linarith)
      unfold wedge at hw
      exact hw.imp (by intro h; linarith) (by intro h; linarith)
    | have hw := wedgeClose (-x-z) (2*z) (-u-t) (2*t) (by linarith) (by linarith) (by linarith) (by linarith)
      unfold wedge at hw
      exact hw.imp (by intro h; linarith) (by intro h; linarith)
    | have hw := wedgeClose (z+x) (z-x) (t+u) (t-u) (by linarith) (by linarith) (by linarith) (by linarith)
      unfold wedge at hw
      exact hw.imp (by intro h; linarith) (by intro h; linarith)

/-- Four vectors in a common closed half-plane have two tips at distance at most
the longer of their radii. Coordinates are taken along the proposed supporting line. -/
theorem halfPlaneFour (x y : Fin 4 → ℝ) (hy : ∀ i, 0 ≤ y i) :
    ∃ i j : Fin 4, i ≠ j ∧
      ((x i-x j)^2+(y i-y j)^2 ≤ (x i)^2+(y i)^2 ∨
       (x i-x j)^2+(y i-y j)^2 ≤ (x j)^2+(y j)^2) := by
  let z := fun i => y i / Real.sqrt 3
  obtain ⟨i,j,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => sector (x i) (z i)) (by decide)
  have w := sectorClose (x:=x i) (u:=x j) (z:=z i) (t:=z j)
    (div_nonneg (hy i) (Real.sqrt_nonneg _)) (div_nonneg (hy j) (Real.sqrt_nonneg _)) same
  have sq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have nz : Real.sqrt 3 ≠ 0 := by positivity
  have yy (a : Fin 4) : y a = z a * Real.sqrt 3 := (div_mul_cancel₀ _ nz).symm
  refine ⟨i,j,ne,?_⟩
  rw [yy i,yy j,← sub_mul,mul_pow,mul_pow,mul_pow,sq]
  rcases w with h|h
  · left; linarith
  · right; linarith

def sqLength (a b : Plane) := (a.1-b.1)^2 + (a.2-b.2)^2

theorem sqLength_eq (a b : Plane) : length a b ^ 2 = sqLength a b := by
  unfold length sqLength
  exact Real.sq_sqrt (by positivity)

def along (a b p : Plane) := (b.1-a.1)*(p.1-a.1) + (b.2-a.2)*(p.2-a.2)

theorem rotated (a b u v : Plane) :
    (along a b u-along a b v)^2+(det a b u-det a b v)^2 = sqLength a b * sqLength u v := by
  unfold along det sqLength; ring

/-- Four neighbors which are pairwise farther apart than either is from the
center certify that every segment from the center to a different point is
a nonboundary edge. Only comparisons between individual lengths are needed. -/
theorem fourNeighborRule {ι : Type*} (p : ι → Plane) (a b : ι) (nb : Fin 4 → ι)
    (distinct : p a ≠ p b)
    (far : ∀ i j, i ≠ j → max (length (p a) (p (nb i))) (length (p a) (p (nb j))) <
      length (p (nb i)) (p (nb j))) : ¬supported p a b := by
  let x := fun i => along (p a) (p b) (p (nb i))
  let y := fun i => det (p a) (p b) (p (nb i))
  have scale : 0 < sqLength (p a) (p b) := by
    unfold sqLength
    by_contra! h
    have hx : (p a).1 = (p b).1 := by nlinarith [sq_nonneg ((p a).2 - (p b).2),sq_nonneg ((p a).1-(p b).1)]
    have hy : (p a).2 = (p b).2 := by rw [hx] at h; nlinarith
    exact distinct (Prod.ext hx hy)
  have radial (i : Fin 4) : (x i)^2+(y i)^2 = sqLength (p a) (p b)*sqLength (p a) (p (nb i)) := by
    unfold x y along det sqLength; ring
  have forbid (i j : Fin 4) (ne : i ≠ j) :
      max ((x i)^2+(y i)^2) ((x j)^2+(y j)^2) < (x i-x j)^2+(y i-y j)^2 := by
    rw [radial,radial,show (x i-x j)^2+(y i-y j)^2 = _ from rotated (p a) (p b) (p (nb i)) (p (nb j))]
    rw [max_lt_iff] at *
    have far' := max_lt_iff.mp (far i j ne)
    constructor
    · apply mul_lt_mul_of_pos_left _ scale
      rw [← sqLength_eq,← sqLength_eq]
      exact pow_lt_pow_left₀ far'.1 (Real.sqrt_nonneg _) (by decide)
    · apply mul_lt_mul_of_pos_left _ scale
      rw [← sqLength_eq,← sqLength_eq]
      exact pow_lt_pow_left₀ far'.2 (Real.sqrt_nonneg _) (by decide)
  intro h
  obtain ⟨i,j,hne,close⟩ := (show ∃ i j : Fin 4, i ≠ j ∧
      ((x i-x j)^2+(y i-y j)^2 ≤ (x i)^2+(y i)^2 ∨
       (x i-x j)^2+(y i-y j)^2 ≤ (x j)^2+(y j)^2) from by
    rcases h with up|down
    · exact halfPlaneFour x y (fun i => up (nb i))
    · obtain ⟨i,j,ne,w⟩ := halfPlaneFour x (fun i => -y i) (fun i => neg_nonneg.mpr (down (nb i)))
      refine ⟨i,j,ne,?_⟩
      simpa only [neg_sub_neg,neg_sq,sub_sq_comm (y j) (y i)] using w)
  exact close.elim (not_le_of_gt (lt_of_le_of_lt (le_max_left _ _) (forbid i j hne)))
    (not_le_of_gt (lt_of_le_of_lt (le_max_right _ _) (forbid i j hne)))

theorem length_comm (p q : Plane) : length p q = length q p := by
  unfold length
  rw [sub_sq_comm p.1 q.1,sub_sq_comm p.2 q.2]

set_option maxHeartbeats 1500000 in
theorem someSelected {ι : Type*} (p : ι → Plane) (f : Fin 4 ↪ ι) :
    ∃ i j, i ≠ j ∧ removed p (f i) (f j) := by
  classical
  let tr (s : Equiv.Perm (Fin 4)) := perimeter p (f (s 1)) (f (s 2)) (f (s 3))
  obtain ⟨s,_,hs⟩ := Finset.exists_max_image Finset.univ tr Finset.univ_nonempty
  let a := f (s 0)
  let b := f (s 1)
  let c := f (s 2)
  let d := f (s 3)
  have swap (j : Fin 4) : tr ((Equiv.swap 0 j).trans s) ≤ tr s := by exact hs _ (by simp)
  have ht1 : perimeter p a c d ≤ perimeter p b c d := by simpa [tr,a,b,c,d,Equiv.swap_apply_def] using swap 1
  have ht2 : perimeter p a b d ≤ perimeter p b c d := by
    have w : perimeter p b a d ≤ perimeter p b c d := by simpa [tr,a,b,c,d,Equiv.swap_apply_def] using swap 2
    convert w using 1; unfold perimeter; rw [length_comm (p a) (p b)]; ring
  have ht3 : perimeter p a b c ≤ perimeter p b c d := by
    have w : perimeter p b c a ≤ perimeter p b c d := by simpa [tr,a,b,c,d,Equiv.swap_apply_def] using swap 3
    convert w using 1; unfold perimeter; rw [length_comm (p a) (p b),length_comm (p a) (p c)]; ring
  let m1 := matching p a b c d
  let m2 := matching p a c b d
  let m3 := matching p a d b c
  have distinct {i j : Fin 4} (h : i ≠ j) : f (s i) ≠ f (s j) := f.injective.ne (s.injective.ne h)
  have edge (j l r : Fin 4) (nz : j ≠ 0 ∧ l ≠ 0 ∧ r ≠ 0 ∧ j ≠ l ∧ j ≠ r ∧ l ≠ r)
      (sel : selected p a (f (s j)) (f (s l)) (f (s r))) :
      ∃ i j, i ≠ j ∧ removed p (f i) (f j) :=
    ⟨s 0,s j,s.injective.ne nz.1.symm,f (s l),f (s r),distinct nz.1.symm,distinct nz.2.1.symm,
      distinct nz.2.2.1.symm,distinct nz.2.2.2.1,distinct nz.2.2.2.2.1,distinct nz.2.2.2.2.2,Or.inl sel⟩
  by_cases first : m2 ≤ m1 ∧ m3 ≤ m1
  · exact edge 1 2 3 (by decide) ⟨first.1,first.2,ht1,ht2,ht3⟩
  · by_cases second : m3 ≤ m2
    · apply edge 2 1 3 (by decide)
      change selected p a c b d
      have h1 : m1 ≤ m2 := by grind
      simpa [selected,m1,m2,m3,matching,perimeter,length_comm,add_comm,add_left_comm,add_assoc] using
        (show m1 ≤ m2 ∧ m3 ≤ m2 ∧ perimeter p a b d ≤ perimeter p b c d ∧
          perimeter p a c d ≤ perimeter p b c d ∧ perimeter p a b c ≤ perimeter p b c d from ⟨h1,second,ht2,ht1,ht3⟩)
    · apply edge 3 1 2 (by decide)
      change selected p a d b c
      have h1 : m1 ≤ m3 := by grind
      simpa [selected,m1,m2,m3,matching,perimeter,length_comm,add_comm,add_left_comm,add_assoc] using
        (show m1 ≤ m3 ∧ m2 ≤ m3 ∧ perimeter p a b c ≤ perimeter p b c d ∧
          perimeter p a c d ≤ perimeter p b c d ∧ perimeter p a b d ≤ perimeter p b c d from
          ⟨h1,le_of_not_ge second,ht3,ht1,ht2⟩)

theorem remainingBound {n : ℕ} (p : Fin n → Plane) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (survive : ∀ i j, removed p i j → ¬ G.Adj i j) : 3 * G.edgeFinset.card ≤ n^2 := by
  classical
  have cf : G.CliqueFree 4 := by
    by_contra hn
    let f := SimpleGraph.topEmbeddingOfNotCliqueFree hn
    obtain ⟨i,j,ne,rem⟩ := someSelected p f.toEmbedding
    exact survive _ _ rem (f.map_rel_iff.mpr ne)
  have upper := SimpleGraph.CliqueFree.card_edgeFinset_le (r:=3) cf
  have tur := SimpleGraph.mul_card_edgeFinset_turanGraph_le (n:=n) (r:=3)
  rw [SimpleGraph.card_edgeFinset_turanGraph] at tur
  simp only [Fintype.card_fin] at upper
  omega

def coords : Fin 5 → ℤ × ℤ := ![(0,0),(15,-2),(5,11),(-5,-1),(4,-15)]
def examplePoints (i : Fin 5) : Plane := ((coords i).1,(coords i).2)
def rad (i j : Fin 5) := ((coords i).1-(coords j).1)^2+((coords i).2-(coords j).2)^2
/-- Integer lower bounds for 100 times each distance. -/
def lo : Fin 5 → Fin 5 → ℕ :=
  ![![0,1513,1208,509,1552],![1513,0,1640,2002,1702],![1208,1640,0,1562,2601],
    ![509,2002,1562,0,1664],![1552,1702,2601,1664,0]]

theorem bounds (i j : Fin 5) :
    (lo i j : ℝ) ≤ 100*length (examplePoints i) (examplePoints j) ∧
    100*length (examplePoints i) (examplePoints j) < lo i j + 1 := by
  have cert : ∀ a b : Fin 5, (lo a b : ℤ)^2 ≤ 10000 * rad a b ∧
      10000 * rad a b < ((lo a b : ℤ)+1)^2 := by decide
  have eqn : length (examplePoints i) (examplePoints j)^2 = (rad i j : ℝ) := by
    rw [sqLength_eq]; simp [sqLength,examplePoints,rad]
  have l : (lo i j : ℝ)^2 ≤ 10000 * (rad i j : ℝ) := by exact_mod_cast (cert i j).1
  have u : 10000 * (rad i j : ℝ) < ((lo i j : ℝ)+1)^2 := by exact_mod_cast (cert i j).2
  have hn : 0 ≤ length (examplePoints i) (examplePoints j) := Real.sqrt_nonneg _
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [l,eqn]
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    nlinarith only [u,eqn]

theorem exampleGeneral : general examplePoints := by
  have cert : ∀ i j k : Fin 5, i ≠ j → j ≠ k → i ≠ k →
      ((coords j).1-(coords i).1)*((coords k).2-(coords i).2) -
      ((coords j).2-(coords i).2)*((coords k).1-(coords i).1) ≠ (0:ℤ) := by decide
  intro i j k h1 h2 h3
  unfold det examplePoints; dsimp
  exact_mod_cast cert i j k h1 h2 h3

theorem exampleDistinct : examplePoints 0 ≠ examplePoints 3 := by
  intro eqn
  have hx := congrArg Prod.fst eqn
  change ((coords 0).1 : ℝ) = ((coords 3).1 : ℝ) at hx
  exact (show (coords 0).1 ≠ (coords 3).1 by decide) (by exact_mod_cast hx)

theorem exampleNeighbors : fourNeighbors examplePoints 0 := by
  refine ⟨Fin.succ, ?_⟩
  intro i j ne
  have cert : ∀ i j : Fin 4, i ≠ j → max (lo 0 i.succ) (lo 0 j.succ) + 1 ≤ lo i.succ j.succ := by decide
  have h1 : lo 0 i.succ + 1 ≤ lo i.succ j.succ := by have := cert i j ne; omega
  have h2 : lo 0 j.succ + 1 ≤ lo i.succ j.succ := by have := cert i j ne; omega
  have x1 : (lo 0 i.succ : ℝ)+1 ≤ lo i.succ j.succ := by exact_mod_cast h1
  have x2 : (lo 0 j.succ : ℝ)+1 ≤ lo i.succ j.succ := by exact_mod_cast h2
  have u := (bounds 0 i.succ).2; have v := (bounds 0 j.succ).2; have w := (bounds i.succ j.succ).1
  apply max_lt_iff.mpr; constructor <;> linarith

theorem furtherEdge : ¬removed examplePoints 0 3 := by
    rintro ⟨c,d,_,a,b,h,g,l,sel⟩
    have cert : ∀ c d : Fin 5, 0 ≠ c → 0 ≠ d → 3 ≠ c → 3 ≠ d → c ≠ d →
        lo 0 3 + lo c d + 2 ≤ lo 0 c + lo 3 d ∨ lo 0 3 + lo c d + 2 ≤ lo 0 d + lo 3 c := by decide
    have one := (bounds 0 3).2
    have two := (bounds c d).2
    have three := (bounds 0 c).1
    have four := (bounds 3 d).1
    have five := (bounds 0 d).1
    have six := (bounds 3 c).1
    have cond : matching examplePoints 0 c 3 d ≤ matching examplePoints 0 3 c d ∧
      matching examplePoints 0 d 3 c ≤ matching examplePoints 0 3 c d := by
      rcases sel with s|s
      · exact ⟨s.1,s.2.1⟩
      · have u := s.1
        have v := s.2.1
        unfold matching at u v ⊢
        rw [length_comm (examplePoints 3) (examplePoints 0)] at u v
        constructor <;> linarith
    obtain ⟨u,v⟩ := cond
    unfold matching at u v
    rcases cert c d a b h g l with le|le
    · have w : (lo 0 3 : ℝ) + lo c d + 2 ≤ lo 0 c + (lo 3 d : ℝ) := by exact_mod_cast le
      linarith
    · have w : (lo 0 3 : ℝ) + lo c d + 2 ≤ lo 0 d + (lo 3 c : ℝ) := by exact_mod_cast le
      linarith

end HullLengths

open HullLengths

theorem OMA.solution : type_of% @OMA.S_mo_235776.main := by
  refine ⟨fun n p G _ => remainingBound p G, ⟨?_, ?_⟩, noDetector⟩
  · rintro n p a b distinct ⟨nb,far⟩
    exact fourNeighborRule p a b nb distinct far
  · exact ⟨examplePoints,0,3,exampleGeneral,exampleDistinct,exampleNeighbors,furtherEdge⟩
