import OMAStatements.S_mo_159657

-- The locked statement is false. The counterexample has p = 2,
-- G = C₃ × C₄, rank = 2, defect = 2, and height = 1.
-- This proof compiled with the locked proposition inlined.
-- The read-only sandbox prevented writing the file directly.

open OMA.S_mo_159657 IsLocalRing
namespace Example159657
noncomputable section

universe r g m

-- Work over the binary power series ring with group C₃ × C₄.
abbrev K := ULift (ZMod 2)
abbrev R := PowerSeries K
abbrev G := Multiplicative (ZMod 3) × ULift (Multiplicative (ZMod 4))
abbrev A := MonoidAlgebra R.{r} G.{g}
abbrev V := Fin 2 → R

scoped instance : IsAdicComplete (maximalIdeal R) R := by
  rw [PowerSeries.maximalIdeal_eq_span_X]
  infer_instance

scoped instance : CharP R 2 :=
  charP_of_injective_ringHom PowerSeries.C_injective 2

scoped instance : CharP (ResidueField R) 2 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).2
  simpa only [map_natCast, map_zero] using congrArg (residue R) (CharP.cast_eq_zero R 2)

scoped instance : CharP A 2 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).2
  simpa only [map_natCast, map_zero] using congrArg (algebraMap R A) (CharP.cast_eq_zero R 2)

def u : G := (Multiplicative.ofAdd 1, 1)
def v : G := (Multiplicative.ofAdd 2, 1)
lemma uu : u * u = v := by decide
lemma vv : v * v = u := by decide
lemma uv : u * v = 1 := by decide
lemma vu : v * u = 1 := by decide
lemma nu : (1 : G) ≠ u := by decide
lemma nv : (1 : G) ≠ v := by decide
lemma nuv : u ≠ v := by decide

open MonoidAlgebra

def b : A.{r,g} := single u 1 + single v 1

lemma bc : (b.{r,g}).coeff u = 1 := by
  simp [b, nuv.symm]

lemma cardG : Nat.card G = 12 := by
  simp [G]

lemma defect : HasDefect b 2 2 := by
  constructor
  · let P : Subgroup G := Subgroup.prod ⊥ ⊤
    refine ⟨P, ?_, u, fun _ => mul_comm _ _, ?_⟩
    · unfold P
      rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod]
      simp
    · rw [bc]
      exact Ideal.one_notMem _
  · rintro n ⟨P, hP, _⟩
    have H := P.card_subgroup_dvd_card
    rw [cardG, hP] at H
    by_contra! h
    have : 2 ^ 3 ∣ 12 := (pow_dvd_pow 2 h).trans H
    exact (by decide : ¬ 2 ^ 3 ∣ (12 : ℕ)) this

-- Frobenius squared kills the C₄ component of the support.
lemma fourth (x : A.{r,g}) : ∃ a c d : R, x ^ 4 =
    single (1 : G) a + single u c + single v d := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    have H : ∀ g : G.{g}, g ^ 4 = 1 ∨ g ^ 4 = u ∨ g ^ 4 = v := by decide
    change (∃ a c d : R, (single g (1 : R)) ^ 4 = single (1 : G) a + single u c + single v d)
    rcases H g with h | h | h
    · exact ⟨1, 0, 0, by simp [h]⟩
    · exact ⟨0, 1, 0, by simp [h]⟩
    · exact ⟨0, 0, 1, by simp [h]⟩
  | add x y hx hy =>
    obtain ⟨a,c,d,hx⟩ := hx
    obtain ⟨e,f,g,hy⟩ := hy
    refine ⟨a+e, c+f, d+g, ?_⟩
    have hh : (x+y)^4 = x^4 + y^4 := add_pow_char_pow x y 2 2
    rw [hh, hx, hy]
    simp only [single_add]
    abel
  | smul r x hx =>
    obtain ⟨a,c,d,hx⟩ := hx
    exact ⟨r^4*a, r^4*c, r^4*d, by simp [smul_pow, hx, smul_add, smul_eq_mul]⟩

lemma root (c : R) (h : c ^ 4 = c) : c = 0 ∨ c = 1 := by
  have ht : IsUnit (c^2+c+1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_add, map_pow, map_one]
    exact (by decide : ∀ x : K, IsUnit (x^2+x+1)) _
  have hz : c * (c - 1) * (c^2+c+1) = 0 := by
    calc
      _ = c^4 - c := by ring
      _ = 0 := sub_eq_zero.mpr h
  exact (mul_eq_zero.mp (mul_eq_zero.mp hz |>.resolve_right ht.ne_zero)).imp_right
    sub_eq_zero.mp

lemma block : IsBlock b.{r,g} := by
  refine ⟨fun h => ?_, ?_, fun _ => mul_comm _ _, ?_⟩
  · have := bc.{r,g}
    simp [h] at this
  · rw [← sq, b, add_pow_char _ _ 2]
    simp only [sq, single_mul_single, uu, vv, one_mul, add_comm]
  intro e he _ heb
  have he4 : e ^ 4 = e := by rw [show e ^ 4 = (e*e)*(e*e) by ring, he, he]
  obtain ⟨a,c,d,h⟩ := fourth e
  rw [he4] at h
  subst e
  rw [← sq, add_pow_char _ _ 2, add_pow_char _ _ 2] at he
  simp only [sq, single_mul_single, one_mul, uu, vv] at he
  have hc := congrArg (fun x : A => x.coeff u) he
  have hd := congrArg (fun x : A => x.coeff v) he
  simp [nu, nv, nuv, nuv.symm] at hc hd
  have hr : c ^ 4 = c := by
    calc
      _ = (c*c)*(c*c) := by ring
      _ = c := by rw [hd, hc]
  have h0 := congrArg (fun x : A => x.coeff 1) heb
  simp [b, mul_add, add_mul, single_mul_single, uu, vv, uv, vu, nu.symm, nv.symm] at h0
  rcases root c hr with H | H
  · left
    simp [← h0, ← hd, H]
  · right
    simp [b, ← h0, ← hd, H, CharTwo.add_self_eq_zero]

-- The first factor acts by a matrix of order three and trace one.
def T : Module.End R V where
  toFun x := ![x 1, x 0 + x 1]
  map_add' x y := by
    funext i
    fin_cases i <;> simp
    abel
  map_smul' r x := by
    funext i
    fin_cases i <;> simp [mul_add]

lemma T0 (x : V) : T x 0 = x 1 := rfl
lemma T1 (x : V) : T x 1 = x 0 + x 1 := rfl

lemma Tsum : T + T ^ 2 = 1 := by
  apply LinearMap.ext
  intro x
  funext i
  fin_cases i <;> simp [sq, T0, T1, add_comm, add_left_comm,
    CharTwo.add_self_eq_zero, CharTwo.add_cancel_left]

lemma Tcube : T ^ 3 = 1 := by
  apply LinearMap.ext
  intro x
  funext i
  fin_cases i <;> simp [pow_succ, T0, T1, add_comm, add_left_comm,
    CharTwo.add_self_eq_zero, CharTwo.add_cancel_left]

def rho : G →* Module.End R V where
  toFun g := T ^ g.1.toAdd.val
  map_one' := pow_zero T
  map_mul' g h := by
    change T ^ (g.1.toAdd + h.1.toAdd).val = _
    rw [ZMod.val_add, ← pow_eq_pow_mod _ Tcube, pow_add]

def act : A →ₐ[R] Module.End R V := MonoidAlgebra.lift R _ G rho

scoped instance modV : Module A V := Module.compHom V act.toRingHom

lemma act_smul (x : A) (m : V) : x • m = act x m := rfl

scoped instance tower : IsScalarTower R A V where
  smul_assoc r a m := by
    rw [act_smul, act_smul, map_smul]
    rfl

lemma u_smul (x : V) : (single u (1 : R)) • x = T x := by
  rw [act_smul]
  change MonoidAlgebra.lift R _ G rho (MonoidAlgebra.of R G u) x = _
  rw [MonoidAlgebra.lift_of]
  change (T ^ 1) x = _
  rw [pow_one]

lemma b_smul (x : V) : b • x = x := by
  rw [b, add_smul, u_smul, act_smul]
  change T x + MonoidAlgebra.lift R _ G rho (MonoidAlgebra.of R G v) x = _
  rw [MonoidAlgebra.lift_of]
  change (T + T ^ 2) x = _
  rw [Tsum]
  rfl

def U : Module.End A.{r,g} V.{r} where
  toFun := T
  map_add' := T.map_add
  map_smul' a x := by
    change T (a • x) = a • T x
    rw [← u_smul, ← u_smul, ← mul_smul, ← mul_smul, mul_comm]

lemma unitU : IsUnit U := by
  have H : U ^ 3 = 1 := by
    apply LinearMap.ext
    intro x
    change (T ^ 3) x = x
    rw [Tcube]
    rfl
  exact ⟨⟨U, U^2, by rw [← pow_succ', H], by rw [← pow_succ, H]⟩, rfl⟩

abbrev basis := Pi.basisFun R (Fin 2)
abbrev mat (f : Module.End A V) :=
  LinearMap.toMatrix basis basis (f.restrictScalars R)

lemma entry (f : Module.End A V) (i j : Fin 2) :
    mat f i j = f (Pi.single j 1) i := by
  simp [mat, basis]

lemma traceU : LinearMap.trace R.{r} V.{r} (U.{r,g}.restrictScalars R) = 1 := by
  rw [LinearMap.trace_eq_matrix_trace R basis]
  change Matrix.trace (mat U.{r,g}) = _
  simp [Matrix.trace, Fin.sum_univ_two, entry, U, T0, T1]

-- Commutation with T forces the second column from the first.
lemma entries (f : Module.End A V) :
    mat f 0 1 = mat f 1 0 ∧ mat f 1 1 = mat f 0 0 + mat f 1 0 := by
  have h : T (Pi.single 0 1) = Pi.single 1 1 := by
    funext i
    fin_cases i <;> simp [T0, T1]
  have e : f (Pi.single 1 1) = T (f (Pi.single 0 1)) := by
    rw [← h, ← u_smul, map_smul, u_smul]
  simp only [entry, e, T0, T1, and_self]

lemma trace_nonunit (f : Module.End A V) (hf : ¬ IsUnit f) :
    LinearMap.trace R V (f.restrictScalars R) ∈ maximalIdeal R := by
  have hd : ¬ IsUnit (mat f).det := by
    intro hd
    apply hf
    have hu : IsUnit (f.restrictScalars R) :=
      (LinearMap.isUnit_toMatrix_iff basis).mp
        ((Matrix.isUnit_iff_isUnit_det (mat f)).mpr hd)
    exact (Module.End.isUnit_iff f).mpr ((Module.End.isUnit_iff (f.restrictScalars R)).mp hu)
  obtain ⟨h01, h11⟩ := entries f
  rw [LinearMap.trace_eq_matrix_trace R basis]
  change Matrix.trace (mat f) ∈ maximalIdeal R
  rw [Matrix.det_fin_two, h01, h11, PowerSeries.isUnit_iff_constantCoeff,
    map_sub, map_mul, map_mul, map_add] at hd
  rw [Matrix.trace_fin_two, h11, mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
    map_add, map_add]
  exact (by decide : ∀ a c : K, ¬ IsUnit (a * (a+c) - c*c) →
    ¬ IsUnit (a + (a+c))) _ _ hd

lemma knoerr : IsKnoerr (O := R) (G := G) (M := V) := by
  unfold IsKnoerr
  dsimp only
  apply lt_of_le_of_lt (b := maximalIdeal R)
  · apply Ideal.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩
    exact trace_nonunit f hf
  · have H : (1 : R) ∈ Ideal.span ((fun f : Module.End A V =>
        LinearMap.trace R V (f.restrictScalars R)) '' {f | IsUnit f}) :=
      Ideal.subset_span ⟨U, unitU, traceU⟩
    rw [(Ideal.eq_top_iff_one _).mpr H]
    exact (maximalIdeal.isMaximal R).lt_top

-- Transport to the independent universe of the module in the statement.
lemma transfer {N : Type m} [AddCommGroup N] [Module R.{r} N]
    [Module.Finite R.{r} N] [Module.Free R.{r} N]
    [Module A.{r,g} N] [IsScalarTower R.{r} A.{r,g} N]
    (e : N ≃ₗ[A.{r,g}] V.{r}) :
    IsKnoerr (O := R.{r}) (G := G.{g}) (M := N) := by
  let E := e.conjRingEquiv
  have ht (f : Module.End A.{r,g} N) :
      LinearMap.trace R V ((E f).restrictScalars R) =
      LinearMap.trace R N (f.restrictScalars R) := by
    exact LinearMap.trace_conj' (f.restrictScalars R) (e.restrictScalars R)
  have he (P : Prop → Prop) :
      (fun f : Module.End A.{r,g} N => LinearMap.trace R N (f.restrictScalars R)) ''
        {f | P (IsUnit f)} =
      (fun f : Module.End A.{r,g} V => LinearMap.trace R V (f.restrictScalars R)) ''
        {f | P (IsUnit f)} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨E f, by rwa [isUnit_map_iff], ht f⟩
    · rintro ⟨f, hf, rfl⟩
      refine ⟨E.symm f, by rwa [isUnit_map_iff], ?_⟩
      rw [← ht, E.apply_symm_apply]
  unfold IsKnoerr
  dsimp only
  rw [he Not, he (fun p => p)]
  exact knoerr

scoped instance smallV : Small.{m} V.{r} := by
  unfold V R PowerSeries MvPowerSeries K
  infer_instance

abbrev W := Shrink.{m} V.{r}

scoped instance towerW : IsScalarTower R.{r} A.{r,g} W.{r,m} where
  smul_assoc a c x := by
    apply (Shrink.linearEquiv A.{r,g} V.{r}).injective
    rw [map_smul, smul_assoc]
    change _ = (Shrink.linearEquiv R.{r} V.{r}) (a • c • x)
    rw [map_smul]
    exact congrArg (a • ·) ((Shrink.linearEquiv A.{r,g} V.{r}).map_smul c x).symm

lemma smallBlock : ∀ x : W.{r,m}, b.{r,g} • x = x := by
  intro x
  apply (Shrink.linearEquiv A.{r,g} V.{r}).injective
  rw [map_smul, b_smul]

lemma smallKnoerr : IsKnoerr (O := R.{r}) (G := G.{g}) (M := W.{r,m}) :=
  transfer (Shrink.linearEquiv A.{r,g} V.{r})

lemma rankW : Module.finrank R.{r} W.{r,m} = 2 := by
  rw [(Shrink.linearEquiv R.{r} V.{r}).finrank_eq, Module.finrank_pi]
  rfl

end
end Example159657

open Example159657

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159657.main) := by
  intro H
  have hx := H R 2 G W b 2 2 1 (by decide) block defect smallBlock smallKnoerr
    (by rw [cardG]; unfold ExactPower; decide)
    (by rw [rankW]; unfold ExactPower; decide)
  omega
