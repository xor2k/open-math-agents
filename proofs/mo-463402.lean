import OMAStatements.S_mo_463402
open scoped Classical BigOperators
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point Polynomial OMA.S_mo_463402
noncomputable section
namespace Helper
lemma modFive (r : ℚ) :
    r^3-r^2+5*r+19 ≠ 0 ∧ 17*r^3+255*r^2-528*r+272 ≠ 0 := by
  have aux : ∀ a b : ZMod 5, (a^3-a^2*b+5*a*b^2+19*b^3 = 0 ∨
      17*a^3+255*a^2*b-528*a*b^2+272*b^3 = 0) → a = 0 ∧ b = 0 := by decide
  rw [← not_or]
  intro h
  have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have e : r.num^3-r.num^2*(r.den:ℤ)+5*r.num*r.den^2+19*(r.den:ℤ)^3 = 0 ∨
      17*r.num^3+255*r.num^2*r.den-528*r.num*(r.den:ℤ)^2+272*(r.den:ℤ)^3 = 0 := by
    rw [← r.num_div_den] at h
    rcases h with h|h
    · left
      field_simp at h
      apply Int.cast_injective (α := ℚ)
      push_cast
      linear_combination h
    · right
      field_simp at h
      apply Int.cast_injective (α := ℚ)
      push_cast
      linear_combination h
  have em := aux r.num r.den (by
    rcases e with e|e
    · left
      simpa using congrArg (Int.castRingHom (ZMod 5)) e
    · right
      simpa using congrArg (Int.castRingHom (ZMod 5)) e)
  obtain ⟨a,b,hb⟩ := r.isCoprime_num_den
  have := congrArg (Int.castRingHom (ZMod 5)) hb
  simp [em.1, em.2] at this
  exact (by decide : (0 : ZMod 5) ≠ 1) this

lemma irr : Irreducible fieldPoly := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have h : fieldPoly.natDegree = 3 := by unfold fieldPoly; compute_degree!
    simp [h]
  · intro x
    simpa [IsRoot, fieldPoly] using (modFive x).1

lemma ar : arithmetic16 := by
  refine ⟨fun r => (modFive r).2, by norm_num, ?_, ?_⟩
  · norm_num [originalE, Δ, b₂, b₄, b₆, b₈]
  · intro z hz
    norm_num [j16, originalE, c₄, Δ, b₂, b₄, b₆, b₈] at hz
    field_simp at hz
    norm_cast at hz
    omega
lemma model : models := by
  intro F _ _
  unfold sourcePoly4 toSource fromSource
  refine ⟨fun s h => ⟨?_, ?_⟩, fun s h => ⟨?_, ?_⟩, fun x y => ⟨?_, ?_⟩⟩
  · linear_combination ((s^3+s^2+5*s-19)/72)*h
  · linear_combination (-(1+s)/24)*h
  · linear_combination ((9*s^3-36*s^2+57*s-54)/8)*h
  · linear_combination ((s-1)/8)*h
  · intro h
    linear_combination 46656*h
  · intro h
    linear_combination h/46656

lemma lineFree : noLine := by
  intro x y z c h a b d
  have e : (1+c+c^2)*x = 0 := by linear_combination h - (1+c)*a - b
  have hx := (mul_eq_zero.mp e).resolve_left (by nlinarith [sq_nonneg (2*c+1)])
  simp [b,a,hx]

lemma splitQ : traceSplitting := by
  intro V W _ _ _ _ _ _ i t ht
  have h (x : V) : t (i ((1/3:ℚ) • x)) = x := by
    rw [ht, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    norm_num
  let e : W ≃ₗ[ℚ] V × LinearMap.ker t :=
    { toFun := fun w => ((1/3:ℚ) • t w, ⟨w-i ((1/3:ℚ) • t w), by
        rw [LinearMap.mem_ker, map_sub, h, sub_self]⟩)
      invFun := fun p => i p.1 + p.2
      map_add' := by intros; ext <;> simp [smul_add] <;> abel
      map_smul' := by intros; ext <;> simp [smul_sub] <;> exact smul_comm _ _ _
      left_inv := by intro w; simp
      right_inv := by
        rintro ⟨v,u⟩
        have hu : t u = 0 := u.property
        have hv : (1/3:ℚ) • t (i v) = v := by rw [← map_smul, ← map_smul, h]
        apply Prod.ext
        · exact (show (1/3:ℚ) • t (i v + u) = v by rw [map_add, hu, add_zero, hv])
        · apply Subtype.ext
          change i v + u.val - i ((1/3:ℚ) • t (i v + u)) = u.val
          rw [map_add, hu, add_zero, hv, add_sub_cancel_left] }
  exact ⟨e, fun _ => ⟨rfl,rfl⟩, fun _ _ => rfl, e.finrank_eq.trans Module.finrank_prod⟩

section
variable (W : WeierstrassCurve ℚ) {K L M : Type} [Field K] [CharZero K]
  [Field L] [CharZero L] [Field M] [CharZero M]
  [DecidableEq K] [DecidableEq L] [DecidableEq M]

lemma compPush (e : K →ₐ[ℚ] L) (d : L →ₐ[ℚ] M) (P : pts W K) :
    push W d (push W e P) = push W (d.comp e) P := by
  cases P <;> rfl

lemma fixPush (e : K →ₐ[ℚ] L) (P : pts W ℚ) :
    push W e (push W (Algebra.ofId ℚ K) P) = push W (Algebra.ofId ℚ L) P := by
  refine (compPush W (Algebra.ofId ℚ K) e P).trans ?_
  have h : e.comp (Algebra.ofId ℚ K) = Algebra.ofId ℚ L := by ext
  exact congrArg (fun f : ℚ →ₐ[ℚ] L => push W f P) h

lemma descend [IsGalois ℚ L] [FiniteDimensional ℚ L] (P : pts W L)
    (h : ∀ σ : Gal(L/ℚ), push W σ.toAlgHom P = P) :
    ∃ Q : pts W ℚ, push W (Algebra.ofId ℚ L) Q = P := by
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some x y hxy =>
    have hh (σ : Gal(L/ℚ)) : σ x = x ∧ σ y = y := Point.some.inj (h σ)
    obtain ⟨a,rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) x).mpr (fun σ => (hh σ).1)
    obtain ⟨b,rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) y).mpr (fun σ => (hh σ).2)
    have hab := (map_nonsingular W.toAffine (algebraMap ℚ L).injective a b).mp hxy
    exact ⟨Point.some a b ((map_nonsingular W.toAffine (algebraMap ℚ ℚ).injective a b).mpr hab),rfl⟩
end

lemma tracePts : pointTrace := by
  intro W K L _ _ _ _ _ _ _ hc i j
  have hj : Function.Injective j := Point.map_injective (W':=W.toAffine) (Algebra.ofId ℚ L)
  let T : pts W K →+ pts W L := ∑ e : K →ₐ[ℚ] L, push W e
  have eq (P : pts W K) : T P = ∑ e : K →ₐ[ℚ] L, push W e P := by
    simp [T]
  have ex (P : pts W K) : ∃ Q, j Q = T P := by
    apply descend
    intro σ
    rw [eq, map_sum]
    apply Fintype.sum_equiv (AlgEquiv.arrowCongr (AlgEquiv.refl) σ)
    intro e
    exact compPush W e σ.toAlgHom P
  choose t ht using ex
  let tr : pts W K →+ pts W ℚ :=
    { toFun := t
      map_zero' := hj (by rw [ht, _root_.map_zero, _root_.map_zero])
      map_add' := fun x y => hj (by rw [ht, map_add, map_add, ht, ht]) }
  have ti (A : pts W ℚ) : tr (i A) = 3 • A := by
    apply hj
    change j (t _) = _
    rw [ht, eq, map_nsmul]
    simp [i, fixPush, hc, j]
  let f : (pts W ℚ × tr.ker) →+ pts W K :=
    { toFun := fun p => i p.1 + p.2
      map_zero' := by simp
      map_add' := by intros; simp; abel }
  let g : pts W K →+ (pts W ℚ × tr.ker) :=
    { toFun := fun P => (tr P, ⟨3 • P - i (tr P), by
        rw [AddMonoidHom.mem_ker, map_sub, ti, map_nsmul, sub_self]⟩)
      map_zero' := by ext <;> simp
      map_add' := by intros; ext <;> simp [smul_add] <;> abel }
  refine ⟨tr, fun P => (ht P).trans (eq P), ti, f, g, fun _ _ => rfl,
    fun _ => ⟨rfl,rfl⟩, fun P => add_sub_cancel _ _, ?_⟩
  rintro ⟨A,H⟩
  have e : tr (i A + H.val) = 3 • A := by rw [map_add, ti, H.property, add_zero]
  apply Prod.ext e
  apply Subtype.ext
  change 3 • (i A + H.val) - i (tr (i A + H.val)) = 3 • H.val
  rw [e, smul_add, map_nsmul, add_sub_cancel_left]
section
variable {F : Type} [Field F] [CharZero F]

lemma shortEq (x y : F) : (E F).toAffine.Equation x y ↔
    y^2 = x^3+16780581*x+19628039286 := by
  simp [equation_iff, E, baseE, WeierstrassCurve.baseChange, WeierstrassCurve.map]

lemma smooth (x y : F) (h : y^2 = x^3+16780581*x+19628039286) :
    (E F).toAffine.Nonsingular x y := by
  have he : (E F).Δ ≠ 0 := by
    norm_num [E,baseE,WeierstrassCurve.baseChange, WeierstrassCurve.map, Δ,b₂,b₄,b₆,b₈]
  have : (E F).IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr he)
  exact equation_iff_nonsingular.mp ((shortEq x y).mpr h)

def q3 (c : F) := -c^3
def q2 (b c : F) := -3*b*c^2+q3 c
def q1 (a b c m : F) := (m^2-3*a)*c^2-3*b^2*c+q2 b c-5*q3 c
def q0 (a b c m : F) := 2*(m^2-3*a)*b*c-b^3+q1 a b c m-5*q2 b c-19*q3 c

set_option maxHeartbeats 3000000 in
lemma onCurve (s : F) (hs : cubic s = 0) : (E F).toAffine.Nonsingular (px s) (py s) := by
  apply smooth
  let a := (x0:F)/(8*(oddDen:F))
  let b := (x1:F)/(8*(oddDen:F))
  let c := (x2:F)/(8*(oddDen:F))
  have e : px s = a+b*s+c*s^2 := by unfold px a b c; ring
  unfold py
  rw [e]
  unfold cubic at hs
  norm_num [a,b,c,x0,x1,x2,oddDen,slopeQ,interceptQ]
  linear_combination (norm := (norm_num [q0,q1,q2,q3,a,b,c,x0,x1,x2,oddDen,slopeQ,interceptQ]; ring)) (q3 c*s^3+q2 b c*s^2+q1 a b c (slopeQ:F)*s+q0 a b c (slopeQ:F))*hs
end

abbrev C2 := PadicAlgCl 2

lemma two : ‖(2:C2)‖ = 1/2 := by
  have h := PadicAlgCl.norm_extends 2 ((2:ℕ) : ℚ_[2])
  rw [Padic.norm_p, map_natCast] at h
  norm_num at h
  exact h

lemma plus {x y : C2} (h : ‖y‖ < ‖x‖) : ‖x+y‖ = ‖x‖ := by
  apply le_antisymm ((PadicAlgCl.isNonarchimedean 2 x y).trans (max_le le_rfl h.le))
  by_contra! h'
  have e := PadicAlgCl.isNonarchimedean 2 (x+y) (-y)
  rw [add_neg_cancel_right, norm_neg] at e
  exact (max_lt h' h).not_ge e

lemma bound (n : ℕ) : ‖(n:C2)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ n

lemma oddNorm (n : ℕ) : ‖(1:C2) + 2*n‖ = 1 := by
  rw [plus, norm_one]
  rw [norm_mul, two, norm_one]
  linarith [bound n]

lemma slopeLarge : 1 < ‖(slopeQ:C2)‖ := by
  have a := oddNorm 2457416149840703031732359254532015365798593659879291062739187804189600775678
  norm_num at a
  norm_num [slopeQ, norm_div]
  have b := oddNorm 25141609689120130464762874575912070812965437562911903093024750984381521009
  rw [← one_mul (1 + _ : C2)] at b
  have e := congrArg (fun r : ℝ => ‖(2:C2)‖ * r) b
  change ‖(2:C2)‖ * ‖_‖ = ‖(2:C2)‖ * 1 at e
  rw [← norm_mul, two] at e
  norm_num at e
  rw [a,e]
  norm_num

lemma bigger {x y : C2} (h : (E C2).toAffine.Nonsingular x y) (hx : 1 < ‖x‖) :
    ∃ a b, ∃ (hab : (E C2).toAffine.Nonsingular a b), ‖x‖ < ‖a‖ ∧
      Point.some x y h + Point.some x y h = Point.some a b hab := by
  have ha : ‖(16780581:C2)‖ ≤ 1 := by simpa using bound 16780581
  have hb : ‖(19628039286:C2)‖ ≤ 1 := by simpa using bound 19628039286
  have hc : ‖(3:C2)‖ = 1 := by have hh := oddNorm 1; norm_num at hh; exact hh
  have hx2 : 1 < ‖x‖^2 := one_lt_pow₀ hx (by decide)
  have hx3 : ‖x‖ < ‖x‖^3 := by nlinarith
  have hy : ‖y‖^2 = ‖x‖^3 := by
    rw [← norm_pow, (shortEq x y).mp h.1, add_assoc, plus, norm_pow]
    rw [norm_pow]
    apply (PadicAlgCl.isNonarchimedean 2 _ _).trans_lt
    rw [norm_mul]
    exact max_lt ((mul_le_of_le_one_left (norm_nonneg x) ha).trans_lt hx3) (by linarith)
  have yn : y ≠ 0 := by intro e; rw [e,norm_zero] at hy; nlinarith
  have ne : y ≠ (E C2).toAffine.negY x y := by
    simp [negY,E,baseE,WeierstrassCurve.baseChange,WeierstrassCurve.map]
    intro e
    apply yn
    linear_combination e/2
  refine ⟨_,_,_,?_,add_of_Y_ne ne⟩
  rw [slope_of_Y_ne rfl ne]
  simp [addX, negY,E,baseE,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have hs : ‖x‖ < ‖((3*x^2+16780581)/(y+y))^2‖ := by
    rw [norm_pow, norm_div, plus, norm_mul, hc, one_mul, norm_pow, ← two_mul,
      norm_mul, two, div_pow, mul_pow, hy]
    · rw [lt_div_iff₀ (by positivity)]
      nlinarith [show 0 < ‖x‖^4 by positivity]
    · rw [norm_mul, hc, one_mul, norm_pow]
      exact ha.trans_lt hx2
  rw [sub_eq_add_neg, sub_eq_add_neg, plus, plus] <;> simp only [norm_neg, hs, plus (show ‖-x‖ <
    ‖((3*x^2+16780581)/(y+y))^2‖ by simpa using hs)]

def size : pts baseE C2 → ℝ
  | .zero => 0
  | .some x _ _ => ‖x‖

lemma small (P : pts baseE C2) (n : ℕ) (hn : 0 < n) (h : n • P = 0) : size P ≤ 1 := by
  let f (k : ℕ) := size (k • P)
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image (Finset.range n) f (Finset.nonempty_range_iff.mpr hn.ne')
  have upper (m : ℕ) : size (m • P) ≤ size (k • P) := by
    have e : m • P = (m % n) • P := by
      conv => lhs; rw [← Nat.mod_add_div m n, add_smul, mul_comm n, mul_smul, h, smul_zero, add_zero]
    rw [e]
    exact hk _ (Finset.mem_range.mpr (Nat.mod_lt m hn))
  by_contra! hP
  have hu := upper 1
  rw [one_smul] at hu
  have hd := upper (k+k)
  rw [add_smul] at hd
  have hh := hP.trans_le hu
  generalize k • P = Q at hh hd
  cases Q with
  | zero => change (1:ℝ) < 0 at hh; norm_num at hh
  | some x y hxy =>
    obtain ⟨a,b,hab,ha,e⟩ := bigger hxy hh
    rw [e] at hd
    exact ha.not_ge hd


lemma irrational {s : C2} (hs : cubic s = 0) (r : ℚ) : s ≠ (r:C2) := by
  intro e
  rw [e] at hs
  unfold cubic at hs
  exact (modFive r).1 (by exact_mod_cast hs)

lemma triple : ∃ s t u : C2, cubic s = 0 ∧ cubic t = 0 ∧ cubic u = 0 ∧
    px t ≠ px u ∧ px t + px u + px s = (slopeQ:C2)^2 := by
  let p : C2[X] := X^3-X^2+5*X+19
  have hp : p.natDegree = 3 := by unfold p; compute_degree!
  obtain ⟨s,h⟩ := IsAlgClosed.exists_root p (by
    intro e
    have := natDegree_eq_of_degree_eq_some (show p.degree = (↑(0:ℕ) : WithBot ℕ) from e)
    omega)
  have hs : cubic s = 0 := by simpa [p,IsRoot,cubic] using h
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (-3*s^2+2*s-19) (show 0 < 2 by decide)
  have dn : d ≠ 0 := by
    intro he
    rw [he] at hd
    apply irrational hs (95/7)
    unfold cubic at hs
    push_cast
    linear_combination (-9*hs + (3*s-1)*hd)/14
  let t := (1-s+d)/2
  let u := (1-s-d)/2
  refine ⟨s,t,u,hs,?_,?_,?_,?_⟩
  · unfold cubic t
    unfold cubic at hs
    linear_combination hs + ((1-3*s+d)/8)*hd
  · unfold cubic u
    unfold cubic at hs
    linear_combination hs + ((1-3*s-d)/8)*hd
  · intro eq
    have den : (8:C2)*oddDen ≠ 0 := by norm_num [oddDen]
    unfold px at eq
    have e := (div_left_inj' den).mp eq
    have ee : d*((x1:C2)+(x2:C2)*(1-s)) = 0 := by
      unfold t u at e
      linear_combination e
    have z := (mul_eq_zero.mp ee).resolve_left dn
    apply irrational hs (1+(x1:ℚ)/x2)
    push_cast
    have hn : (x2:C2) ≠ 0 := by norm_num [x2]
    field_simp
    linear_combination -z
  · unfold px t u
    norm_num [slopeQ,x0,x1,x2,oddDen]
    linear_combination (norm := (norm_num [x2,oddDen]; ring)) ((x2:C2)/(16*oddDen))*hd

def pt {F : Type} [Field F] [CharZero F] (s : F) (hs : cubic s = 0) : pts baseE F :=
  Point.some _ _ (onCurve s hs)

lemma same {F : Type} [Field F] {W : Affine F} {x y a b : F}
    {h : W.Nonsingular x y} {g : W.Nonsingular a b} (e : x = a) (f : y = b) :
    Point.some x y h = Point.some a b g := by subst a b; rfl

lemma collinear {s t u : C2} (hs : cubic s = 0) (ht : cubic t = 0) (hu : cubic u = 0)
    (ne : px t ≠ px u) (e : px t + px u + px s = (slopeQ:C2)^2) :
    pt t ht + pt u hu + pt s hs = 0 := by
  have sl : (E C2).toAffine.slope (px t) (px u) (py t) (py u) = (slopeQ:C2) := by
    rw [slope_of_X_ne ne, div_eq_iff (sub_ne_zero.mpr ne)]
    unfold py
    ring
  have ax : (E C2).toAffine.addX (px t) (px u) (slopeQ:C2) = px s := by
    simp [addX,E,baseE,WeierstrassCurve.baseChange,WeierstrassCurve.map]
    linear_combination -e
  apply eq_neg_iff_add_eq_zero.mp
  unfold pt
  rw [add_of_X_ne ne, neg_some]
  apply same
  · rw [sl,ax]
  · rw [sl]
    unfold addY
    unfold negAddY
    rw [ax]
    congr 1
    unfold py
    ring

lemma transport {F : Type} [Field F] [CharZero F] [DecidableEq F] (s : F)
    (hs : cubic s = 0) (e : F →ₐ[ℚ] C2) (t : C2) (ht : cubic t = 0) (et : e s = t) :
    push baseE e (pt s hs) = pt t ht := by
  unfold pt push
  rw [map_some]
  apply same <;> simp [py,px,et,map_ofNat]

lemma rootEq [Fact (Irreducible fieldPoly)] : cubic (AdjoinRoot.root fieldPoly) = 0 := by
  have h := AdjoinRoot.isRoot_root fieldPoly
  rw [IsRoot, eval_map] at h
  change fieldPoly.eval₂ (AdjoinRoot.of fieldPoly) (AdjoinRoot.root fieldPoly) = 0 at h
  unfold fieldPoly at h
  rw [eval₂_add,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_pow] at h
  simp at h
  exact h

lemma gain : familyGain := by
  refine ⟨irr, ?_⟩
  let _ : Fact (Irreducible fieldPoly) := ⟨irr⟩
  intro K r
  have hr : cubic r = 0 := rootEq
  refine ⟨onCurve r hr, ?_⟩
  intro n hn R eq
  let Q := push baseE (Algebra.ofId ℚ C2) R
  have mult (x : C2) (hx : cubic x = 0) : n • pt x hx = Q := by
    have e : fieldPoly.eval₂ (Algebra.ofId ℚ C2).toRingHom x = 0 := by
      simpa [fieldPoly,cubic,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_ofNat] using hx
    let f : K →ₐ[ℚ] C2 := AdjoinRoot.liftAlgHom fieldPoly (Algebra.ofId ℚ C2) x e
    have ef : f r = x := AdjoinRoot.liftAlgHom_root _ _ _ _
    rw [← transport r hr f x hx ef, ← map_nsmul]
    exact (congrArg (push baseE f) eq).trans (fixPush baseE f R)
  obtain ⟨s,t,u,hs,ht,hu,ne,e⟩ := triple
  have h := congrArg (fun P : pts baseE C2 => n • P) (collinear hs ht hu ne e)
  simp only [smul_add, smul_zero, mult] at h
  have b (x : C2) (hx : cubic x = 0) : ‖px x‖ ≤ 1 := by
    apply small (pt x hx) (3*n) (by omega)
    rw [mul_smul, mult]
    rw [show (3:ℕ) = 2+1 by rfl, succ_nsmul, two_nsmul]
    exact h
  have ub := PadicAlgCl.isNonarchimedean 2 (px t + px u) (px s)
  rw [e,norm_pow] at ub
  exact (one_lt_pow₀ slopeLarge (show 2 ≠ (0:ℕ) by decide)).not_ge
    (ub.trans (max_le ((PadicAlgCl.isNonarchimedean 2 _ _).trans (max_le (b t ht) (b u hu))) (b s hs)))

end Helper

theorem OMA.solution : type_of% @OMA.S_mo_463402.main :=
  ⟨Helper.tracePts, Helper.splitQ, Helper.lineFree, Helper.ar, Helper.model, Helper.gain⟩
