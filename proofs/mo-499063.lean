import OMAStatements.S_mo_499063

open OMA.S_mo_499063 Module
namespace Jets
noncomputable section

lemma coord {n : ℕ} (p : Ix n) :
    p.2.val + (p.1.val - p.2.val) ≤ n := by omega

lemma cutEq (n : ℕ) (a b : A) : cutJ n a = cutJ n b ↔ EqJ n a b := by
  constructor
  · intro h i j hij
    have H := congrFun h (⟨⟨i+j, by omega⟩, ⟨i, by change i < i+j+1; omega⟩⟩ : Ix n)
    simpa [cutJ] using H
  · intro h
    exact funext fun p => h _ _ (coord p)

lemma rc {n : ℕ} (u : Jet n) : cutJ n (readJ u) = u := by
  funext p
  simp only [cutJ, readJ, dif_pos (coord p)]
  apply congrArg u
  rcases p with ⟨⟨k,hk⟩,⟨i,hi⟩⟩
  change i < k+1 at hi
  have aux (m : ℕ) (hm : m < n+1) (hi' : i < m+1) (eq : m = k) :
      (⟨⟨m,hm⟩,⟨i,hi'⟩⟩ : Ix n) = ⟨⟨k,hk⟩,⟨i,hi⟩⟩ := by subst m; rfl
  apply aux
  exact Nat.add_sub_of_le (by omega)

lemma link (s : ℕ) (u : Jet (s+3)) (a b c d e f : A) :
    prolong s u = ![cutJ s a,cutJ s b,cutJ s c,cutJ s d,cutJ s e,cutJ s f] ↔
      Six s (readJ u) a b c d e f := by
  simp only [Six, Pair, Full, ← cutEq, funext_iff (f := prolong s u)]
  simp [Fin.forall_fin_succ, prolong, multi, and_assoc]
  rfl

lemma dim (n : ℕ) : finrank ℝ (Jet n) * 2 = (n+1)*(n+2) := by
  rw [finrank_pi, Fintype.card_sigma]
  simp only [Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), add_mul, Finset.sum_range_id_mul_two, Nat.add_sub_cancel]
  ring

lemma fullZero (n : ℕ) (u : A) : Full n u 0 0 0 0 ↔ Quadratic (n+3) u := by
  constructor
  · intro high i j hij h
    obtain _|_|_|i := i
    · obtain ⟨k,rfl⟩ : ∃ k, j = k+3 := ⟨j-3, by omega⟩
      exact high.2.2.2 0 k (by omega)
    · obtain ⟨k,rfl⟩ : ∃ k, j = k+2 := ⟨j-2, by omega⟩
      exact high.2.2.1 0 k (by omega)
    · obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
      exact high.2.1 0 k (by omega)
    · exact high.1 i j (by omega)
  · intro h
    unfold Full EqJ X Y
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i j hij <;> apply h <;> omega

lemma bound (n : ℕ) : finrank ℝ (LinearMap.ker (prolong n)) ≤ 6 := by
  let L : LinearMap.ker (prolong n) →ₗ[ℝ] Jet 2 :=
    { toFun := fun u => cutJ 2 (readJ u.val)
      map_add' := by
        intro u v
        funext p
        simp [cutJ, readJ, show p.2.val + (p.1.val-p.2.val) ≤ n+3 by
          have := coord p; omega]
      map_smul' := by
        intro c u
        funext p
        simp [cutJ, readJ, show p.2.val + (p.1.val-p.2.val) ≤ n+3 by
          have := coord p; omega] }
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).2
    intro u hu
    have low := (cutEq 2 (readJ u.val) 0).mp hu
    have hz : prolong n u.val = 0 := u.property
    have high := ((link n u.val 0 0 0 0 0 0).mp (by
      rw [hz]; funext k; fin_cases k <;> rfl)).2
    apply Subtype.ext
    rw [← rc u.val]
    change cutJ _ _ = cutJ (n+3) 0
    apply (cutEq ..).2
    intro i j hij
    by_cases h : i+j ≤ 2
    · exact low i j h
    exact fullZero n _ |>.mp high i j hij (by omega)
  have := LinearMap.finrank_le_finrank_of_injective inj
  have := dim 2
  omega

lemma vec (e n : ℕ) : finrank ℝ (Fin e → Jet n) = e * finrank ℝ (Jet n) := by
  simp [finrank_pi_fintype]

lemma obstruction (q e : ℕ) (h : Short q e) : False := by
  have eq (s : ℕ) : ∃ k : ℕ, k ≤ 6 ∧
      e*((s+1)*(s+2)) + (s+q+3+1)*(s+q+3+2) =
      6*((s+q+1)*(s+q+2)) + 2*k := by
    obtain ⟨L,hL,sur⟩ := h s
    have r := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur, finrank_top, ← hL, vec, vec] at r
    refine ⟨_, bound (s+q), ?_⟩
    rw [← dim, ← dim, ← dim]
    linarith only [r, (prolong (s+q)).finrank_range_add_finrank_ker]
  obtain ⟨a,ha,A⟩ := eq 0
  obtain ⟨b,hb,B⟩ := eq 10
  obtain ⟨c,hc,C⟩ := eq 20
  have he : e = 5 := by
    by_contra! hne
    rcases lt_or_gt_of_ne hne with h'|h' <;> linarith
  subst e
  by_cases hq : q = 0
  · subst q; linarith
  · have : 1 ≤ q := by omega
    linarith

lemma pairZero (n : ℕ) (u : A) : Pair n u 0 0 ↔ Box (n+2) u := by
  constructor
  · intro h i j hij h2
    rcases h2 with hi|hj
    · obtain ⟨k,rfl⟩ : ∃ k, i = k+2 := ⟨i-2, by omega⟩
      exact h.1 k j (by omega)
    · obtain ⟨k,rfl⟩ : ∃ k, j = k+2 := ⟨j-2, by omega⟩
      exact h.2 i k (by omega)
  · intro h
    unfold Pair EqJ X Y
    constructor <;> intro i j hij <;> apply h <;> omega

lemma sixZero (n : ℕ) (u : A) : Six n u 0 0 0 0 0 0 ↔ Box (n+3) u := by
  rw [Six, pairZero, fullZero]
  constructor
  · rintro ⟨p,f⟩ i j hij h
    by_cases h3 : 3 ≤ i+j
    · exact f i j hij h3
    · exact p i j (by omega) h
  · intro h
    constructor <;> intro i j hij h' <;> apply h <;> omega

lemma extend (P : ℕ → ℕ → Prop) (n : ℕ) (u : A)
    (h : ∀ i j, i+j ≤ n → P i j → u i j = 0) :
    ∃ v : A, EqJ n v u ∧ ∀ i j, P i j → v i j = 0 := by
  refine ⟨fun i j => if i+j ≤ n then u i j else 0, ?_, ?_⟩
  · intro i j hij
    exact if_pos hij
  · intro i j hp
    dsimp
    split
    · exact h i j ‹_› hp
    · rfl

lemma symbols : Symbols := by
  refine ⟨pairZero, sixZero, fullZero, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i j => if i = 1 ∧ j = 1 then 1 else 0, (pairZero ..).2 ?_, by simp⟩
    intro i j hij h
    exact if_neg (by omega)
  · intro s u h
    obtain ⟨v,hv,hz⟩ := extend (fun i j => 2 ≤ i ∨ 2 ≤ j) _ u ((pairZero ..).1 h)
    exact ⟨v,hv,fun t => (pairZero ..).2 fun i j _ => hz i j⟩
  · intro s u h
    obtain ⟨v,hv,hz⟩ := extend (fun i j => 2 ≤ i ∨ 2 ≤ j) _ u ((sixZero ..).1 h)
    exact ⟨v,hv,fun t => (sixZero ..).2 fun i j _ => hz i j⟩
  · intro s u h
    obtain ⟨v,hv,hz⟩ := extend (fun i j => 3 ≤ i+j) _ u ((fullZero ..).1 h)
    exact ⟨v,hv,fun t => (fullZero ..).2 fun i j _ => hz i j⟩

lemma pairExact (s : ℕ) (a b : A) :
    (∃ u, Pair (s+2) u a b) ↔ EqJ s (cross a b) 0 := by
  constructor
  · rintro ⟨u,h,k⟩ i j hij
    change a i (j+2) - b (i+2) j = 0
    rw [← h i (j+2) (by omega), ← k (i+2) j (by omega)]
    exact sub_self _
  · intro h
    refine ⟨fun i j => if 2 ≤ i then a (i-2) j else b i (j-2), ?_, ?_⟩
    · intro i j hij
      simp [X]
    · intro i j hij
      simp only [Y]
      split
      · obtain ⟨k,rfl⟩ : ∃ k, i = k+2 := ⟨i-2, by omega⟩
        simp only [Nat.add_sub_cancel]
        exact sub_eq_zero.mp (h k j (by omega))
      · rfl

lemma compD : ComplexD := by
  refine ⟨pairExact, ?_, ?_⟩
  · intro w
    refine ⟨fun i j => w i (j-2), 0, ?_⟩
    funext i j
    simp [cross, X, Y]
  · refine ⟨fun _ _ => 1, 0, fun h => ?_⟩
    have := (pairExact 0 _ _).1 h 0 0 (by omega)
    norm_num [cross,X,Y] at this

lemma grad (s : ℕ) (a b : A) (z : ℝ) (h : EqJ s (curl a b) 0) :
    ∃ u : A, EqJ (s+1) (X u) a ∧ EqJ (s+1) (Y u) b ∧ u 0 0 = z := by
  refine ⟨fun i j => if i = 0 then (if j = 0 then z else b i (j-1)) else a (i-1) j,
    ?_, ?_, by simp⟩
  · intro i j hij
    simp [X]
  · intro i j hij
    cases i with
    | zero => simp [Y]
    | succ i =>
      simp only [Y, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      exact sub_eq_zero.mp (h i j (by omega))

lemma closed {s : ℕ} {u a b : A} (h : EqJ (s+1) (X u) a)
    (k : EqJ (s+1) (Y u) b) : EqJ s (curl a b) 0 := by
  intro i j hij
  change a i (j+1) - b (i+1) j = 0
  rw [← h i (j+1) (by omega), ← k (i+1) j (by omega)]
  exact sub_self _

lemma integrate {s : ℕ} {c d e f : A} (x y : ℝ)
    (h : EqJ s (curl c d) 0) (k : EqJ s (curl d e) 0) (l : EqJ s (curl e f) 0) :
    ∃ u : A, Full (s+1) u c d e f ∧ u 2 0 = x ∧ u 0 2 = y := by
  obtain ⟨a,ac,ad,ax⟩ := grad s c d x h
  obtain ⟨b,bd,be,_⟩ := grad s d e 0 k
  obtain ⟨g,ge,gf,gy⟩ := grad s e f y l
  obtain ⟨p,pa,pb,_⟩ := grad (s+1) a b 0 (fun i j hij =>
    sub_eq_zero.mpr ((ad i j hij).trans (bd i j hij).symm))
  obtain ⟨q,qb,qg,_⟩ := grad (s+1) b g 0 (fun i j hij =>
    sub_eq_zero.mpr ((be i j hij).trans (ge i j hij).symm))
  obtain ⟨u,up,uq,_⟩ := grad (s+2) p q 0 (fun i j hij =>
    sub_eq_zero.mpr ((pb i j hij).trans (qb i j hij).symm))
  have A : EqJ (s+2) (X (X u)) a := fun i j hij =>
    (up (i+1) j (by omega)).trans (pa i j hij)
  have G : EqJ (s+2) (Y (Y u)) g := fun i j hij =>
    (uq i (j+1) (by omega)).trans (qg i j hij)
  exact ⟨u, ⟨fun i j h => (A (i+1) j (by omega)).trans (ac i j h),
    fun i j h => (A i (j+1) (by omega)).trans (ad i j h),
    fun i j h => (G (i+1) j (by omega)).trans (ge i j h),
    fun i j h => (G i (j+1) (by omega)).trans (gf i j h)⟩,
    (A 0 0 (by omega)).trans ax, (G 0 0 (by omega)).trans gy⟩

lemma fullClosed {s : ℕ} {u c d e f : A} (h : Full (s+1) u c d e f) :
    EqJ s (curl c d) 0 ∧ EqJ s (curl d e) 0 ∧ EqJ s (curl e f) 0 :=
  ⟨closed h.1 h.2.1, closed (u := X (Y u)) h.2.1 h.2.2.1,
    closed h.2.2.1 h.2.2.2⟩

lemma compH : ComplexH := by
  refine ⟨?_, ?_, ?_⟩
  · intro s c d e f
    constructor
    · rintro ⟨u,h⟩
      exact fullClosed h
    · rintro ⟨h,k,l⟩
      obtain ⟨u,hu,_⟩ := integrate 0 0 h k l
      exact ⟨u,hu⟩
  · intro l m v
    let e : A := fun i j => v i (j-1)
    let d : A := fun i j => m i (j-1) + e (i+1) (j-1)
    refine ⟨fun i j => l i (j-1) + d (i+1) (j-1), d, e, 0, ?_, ?_, ?_⟩ <;>
      funext i j <;> simp [curl,X,Y,d,e]
  · refine ⟨fun _ _ => 1, 0, 0, 0, fun ⟨u,h⟩ => ?_⟩
    have := (fullClosed (s := 0) h).1 0 0 (by omega)
    norm_num [curl,X,Y] at this

lemma reconcile {s : ℕ} {u a c d : A}
    (h : EqJ (s+1) (X u) c) (k : EqJ (s+1) (Y u) d) (z : u 0 0 = a 0 0)
    (p : EqJ s (c - X a) 0) (q : EqJ s (d - Y a) 0) : EqJ (s+1) u a := by
  intro i j hij
  cases i with
  | succ i => exact (h i j (by omega)).trans (sub_eq_zero.mp (p i j (by omega)))
  | zero =>
    cases j with
    | zero => exact z
    | succ j => exact (k 0 j (by omega)).trans (sub_eq_zero.mp (q 0 j (by omega)))

lemma residual {s : ℕ} {a c d p q l : A}
    (h : EqJ (s+1) (c - X a) p) (k : EqJ (s+1) (d - Y a) q)
    (r : EqJ (s+1) (curl c d) l) : EqJ s (curl p q - l) 0 := by
  intro i j hij
  change p i (j+1) - q (i+1) j - l i j = 0
  rw [← h i (j+1) (by omega), ← k (i+1) j (by omega), ← r i j (by omega)]
  simp only [curl,X,Y,Pi.sub_apply]
  ring

def liftY (a b l : A) : A := fun i j =>
  if j = 0 then a i j else l i (j-1) + b (i+1) (j-1)

lemma liftEq {s : ℕ} {a b b' l : A} (h : EqJ s (curl a b) l)
    (k : EqJ (s+1) b' b) : EqJ (s+1) (liftY a b' l) a := by
  intro i j hij
  cases j with
  | zero => simp [liftY]
  | succ j =>
    simp only [liftY, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    rw [k (i+1) j (by omega), ← h i j (by omega)]
    simp [curl,X,Y]

lemma liftOut (s : ℕ) (a b l : A) : EqJ s (curl (liftY a b l) b) l := by
  intro i j _
  simp [curl,X,Y,liftY]

lemma liftSeven {s : ℕ} {p q r t l m v : A} (h : Two s p q r t l v 0 0) :
    ∃ a b c d e f, Seven (s+1) a b c d e f p q r t l m v := by
  let a : A := fun i j => m i (j-2) - q i (j-2+1) + r (i+1) (j-2)
  let C := p + X a
  let D := q + Y a
  have hc : EqJ s (curl C D) l := by
    intro i j hij
    simp only [C,D,curl,X,Y,Pi.sub_apply,Pi.add_apply,add_sub_add_right_eq_sub]
    exact sub_eq_zero.mp (h.1 i j hij)
  have hd : EqJ s (curl D r) m := by
    intro i j _
    simp [D,curl,X,Y,a]
    ring
  have he : EqJ s (curl r t) v := fun i j hij => sub_eq_zero.mp (h.2 i j hij)
  have E := liftEq he (b' := t) (fun _ _ _ => rfl)
  have F := liftEq hd E
  have G := liftEq hc F
  refine ⟨a,0,_,_,_,t,?_,?_,?_,?_,liftOut _ C _ l,liftOut _ D _ m,liftOut _ r t v⟩
  · intro i j hij
    simp [G i j hij,C]
  · intro i j hij
    simp [F i j hij,D]
  · intro i j hij
    simp [E i j hij,X]
  · intro i j _
    simp [Y]

lemma compP : ComplexP := by
  refine ⟨?_, ?_, ?_⟩
  · intro s a b c d e f
    constructor
    · rintro ⟨u,⟨ha,hb⟩,h⟩
      refine ⟨?_,?_,?_,?_,fullClosed h⟩
      · intro i j hij
        exact sub_eq_zero.mpr ((h.1 i j (by omega)).symm.trans (ha (i+1) j (by omega)))
      · intro i j hij
        exact sub_eq_zero.mpr ((h.2.1 i j (by omega)).symm.trans (ha i (j+1) (by omega)))
      · intro i j hij
        exact sub_eq_zero.mpr ((h.2.2.1 i j (by omega)).symm.trans (hb (i+1) j (by omega)))
      · intro i j hij
        exact sub_eq_zero.mpr ((h.2.2.2 i j (by omega)).symm.trans (hb i (j+1) (by omega)))
    · rintro ⟨p,q,r,t,l,m,v⟩
      obtain ⟨u,h,x,y⟩ := integrate (a 0 0) (b 0 0) l m v
      exact ⟨u, ⟨reconcile h.1 h.2.1 x p q, reconcile h.2.2.1 h.2.2.2 y r t⟩, h⟩
  · intro s p q r t l m v
    constructor
    · rintro ⟨a,b,c,d,e,f,h,k,i,j,u,_,w⟩
      exact ⟨residual h k u, residual i j w⟩
    · exact liftSeven
  · intro w z
    exact ⟨0,0,0,0,curl 0 0 - w,curl 0 0 - z,sub_sub_cancel ..,sub_sub_cancel ..⟩

end
end Jets

theorem OMA.solution : type_of% @OMA.S_mo_499063.main :=
  ⟨Jets.symbols, Jets.compD, Jets.compH, Jets.compP, Jets.link, Jets.obstruction⟩
