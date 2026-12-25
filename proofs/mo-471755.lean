import OMAStatements.S_mo_471755

open OMA.S_mo_471755

namespace OMA.P471755

open CategoryTheory Limits

section cat
variable {l : ℕ} {k K : Type} [Field k] [CharP k l] [Field K] [CharZero K]
  {P D : Type 1} [Category.{0} P] [Preadditive P] [Linear k P] [Category.{0} D] [Preadditive D] [Linear K D]

include k in
theorem kill {X Y : P} (f : X ⟶ Y) : l • f = 0 := by
  rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]

include k K in
theorem fwd (hl : l ≠ 0) (F : P ⥤ D) [F.Additive] (X : P) : IsZero (F.obj X) := by
  rw [IsZero.iff_id_eq_zero, ← F.map_id]
  have h : l • F.map (𝟙 X) = 0 := by rw [← F.map_nsmul, kill (k := k), F.map_zero]
  rw [← Nat.cast_smul_eq_nsmul K] at h
  exact (smul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hl)

include k K in
theorem bwd (hl : l ≠ 0) (G : D ⥤ P) [G.Additive] (Y : D) : IsZero (G.obj Y) := by
  rw [IsZero.iff_id_eq_zero, ← G.map_id]
  have h : 𝟙 Y = l • ((l : K)⁻¹ • 𝟙 Y) := by
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hl), one_smul]
  rw [h, G.map_nsmul, kill (k := k)]

end cat

section grp
variable {k W : Type} [Field k] [Group W]

/-- the norm element -/
noncomputable def N (k W : Type) [Field k] [Group W] [Fintype W] : MonoidAlgebra k W := ∑ w : W, MonoidAlgebra.of k W w

theorem of_mul_N [Fintype W] (g : W) : MonoidAlgebra.of k W g * N k W = N k W := by
  unfold N
  rw [Finset.mul_sum]
  simp only [← map_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl

theorem N_mul_of [Fintype W] (g : W) : N k W * MonoidAlgebra.of k W g = N k W := by
  unfold N
  rw [Finset.sum_mul]
  simp only [← map_mul]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ => rfl

theorem N_central [Fintype W] (x : MonoidAlgebra k W) : N k W * x = x * N k W := by
  induction x using MonoidAlgebra.induction_on with
  | of g => rw [N_mul_of, of_mul_N]
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]
  | smul r a ha => rw [mul_smul_comm, smul_mul_assoc, ha]

theorem N_sq [Fintype W] : N k W * N k W = (Fintype.card W : k) • N k W := by
  change (∑ w : W, MonoidAlgebra.of k W w) * N k W = _
  rw [Finset.sum_mul]
  simp only [of_mul_N]
  rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

theorem N_ne [Fintype W] : N k W ≠ 0 := by
  classical
  intro h
  have h1 : (N k W).coeff 1 = (0 : MonoidAlgebra k W).coeff 1 := by rw [h]
  simp [N, MonoidAlgebra.of_apply, MonoidAlgebra.single_apply] at h1

theorem nonss {l : ℕ} [CharP k l] [Finite W] (h : l ∣ Nat.card W) : ¬ IsSemisimpleRing (MonoidAlgebra k W) := by
  intro hs
  haveI := Fintype.ofFinite W
  have h0 : N k W * N k W = 0 := by
    rw [N_sq, ← Nat.card_eq_fintype_card, (CharP.cast_eq_zero_iff k l _).2 h, zero_smul]
  obtain ⟨J, hJ⟩ := exists_isCompl (Submodule.span (MonoidAlgebra k W) {N k W})
  have h1 : (1 : MonoidAlgebra k W) ∈ Submodule.span (MonoidAlgebra k W) {N k W} ⊔ J := by
    rw [hJ.sup_eq_top]; trivial
  obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.1 h1
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hi
  have h2 : N k W = N k W * j := by
    have h3 : N k W * (b • N k W) = 0 := by
      rw [smul_eq_mul, ← mul_assoc, N_central, mul_assoc, h0, mul_zero]
    calc N k W = N k W * (b • N k W + j) := by rw [hij, mul_one]
      _ = _ := by rw [mul_add, h3, zero_add]
  have h4 : N k W ∈ J := by
    rw [h2]
    exact J.smul_mem (N k W) hj
  have h5 : N k W ∈ Submodule.span (MonoidAlgebra k W) {N k W} ⊓ J :=
    ⟨Submodule.mem_span_singleton_self _, h4⟩
  rw [hJ.inf_eq_bot] at h5
  exact N_ne ((Submodule.mem_bot _).1 h5)

/-- in a commutative group algebra multiplication by an element is linear -/
theorem comm_alg (hc : ∀ a b : W, a * b = b * a) (g : W) (x : MonoidAlgebra k W) :
    MonoidAlgebra.of k W g * x = x * MonoidAlgebra.of k W g := by
  induction x using MonoidAlgebra.induction_on with
  | of h => rw [← map_mul, ← map_mul, hc]
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]
  | smul r a ha => rw [mul_smul_comm, smul_mul_assoc, ha]

theorem simpleTrivial {l : ℕ} [Fact l.Prime] [CharP k l] (hc : ∀ a b : W, a * b = b * a)
    (hW : IsPGroup l W) (V : Type) [AddCommGroup V] [Module (MonoidAlgebra k W) V]
    (hV : IsSimpleModule (MonoidAlgebra k W) V) : TrivialAction k W V := by
  intro g
  obtain ⟨n, hn⟩ := hW g
  set u : MonoidAlgebra k W := MonoidAlgebra.of k W g - 1 with hu
  haveI : CharP (MonoidAlgebra k W) l := charP_of_injective_algebraMap (algebraMap k (MonoidAlgebra k W)).injective l
  have hun : u ^ l ^ n = 0 := by
    rw [hu, sub_pow_char_pow_of_commute l n (Commute.one_right _), ← map_pow, hn, map_one, one_pow, sub_self]
  have huc : ∀ x, u * x = x * u := fun x => by
    rw [hu, sub_mul, mul_sub, comm_alg hc, one_mul, mul_one]
  let E : Submodule (MonoidAlgebra k W) V :=
    { carrier := {v | u • v = 0}
      add_mem' := fun {a b} ha hb => by
        change u • (a + b) = 0
        rw [smul_add, show u • a = 0 from ha, show u • b = 0 from hb, add_zero]
      zero_mem' := smul_zero u
      smul_mem' := fun c x hx => by
        change u • c • x = 0
        rw [smul_smul, huc, ← smul_smul, show u • x = 0 from hx, smul_zero] }
  have hE : E = ⊤ := by
    refine (eq_bot_or_eq_top E).resolve_left fun hbot => ?_
    have hinj : ∀ v : V, u • v = 0 → v = 0 := fun v hv => by
      have : v ∈ E := hv
      rw [hbot] at this
      exact (Submodule.mem_bot _).1 this
    have hall : ∀ (m : ℕ) (v : V), u ^ m • v = 0 → v = 0 := by
      intro m
      induction m with
      | zero => intro v hv; simpa using hv
      | succ m ih =>
        intro v hv
        rw [pow_succ', ← smul_smul] at hv
        exact ih v (hinj _ hv)
    haveI := IsSimpleModule.nontrivial (MonoidAlgebra k W) V
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (hall (l ^ n) v (by rw [hun, zero_smul]))
  intro v
  have hv : v ∈ E := by rw [hE]; trivial
  have h2 : u • v = 0 := hv
  rw [hu, sub_smul, one_smul] at h2
  exact sub_eq_zero.1 h2

theorem exNontriv [CharZero k] [Finite W] [Nontrivial W] : ∃ (V : Type) (_ : AddCommGroup V)
      (_ : Module (MonoidAlgebra k W) V), IsSimpleModule (MonoidAlgebra k W) V ∧ ¬ TrivialAction k W V := by
  by_contra hno
  push Not at hno
  haveI : NeZero (Nat.card W : k) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  let E : Submodule (MonoidAlgebra k W) (MonoidAlgebra k W) :=
    { carrier := {v | ∀ g : W, MonoidAlgebra.of k W g * v = v}
      add_mem' := fun {a b} ha hb g => by rw [mul_add, ha g, hb g]
      zero_mem' := fun g => mul_zero _
      smul_mem' := fun c x hx => by
        have key : ∃ r : k, c * x = r • x := by
          induction c using MonoidAlgebra.induction_on with
          | of g => exact ⟨1, by rw [hx g, one_smul]⟩
          | add a b ha hb =>
            obtain ⟨r, hr⟩ := ha
            obtain ⟨s, hs⟩ := hb
            exact ⟨r + s, by rw [add_mul, hr, hs, add_smul]⟩
          | smul t a ha =>
            obtain ⟨r, hr⟩ := ha
            exact ⟨t * r, by rw [smul_mul_assoc, hr, smul_smul]⟩
        obtain ⟨r, hr⟩ := key
        intro g
        rw [smul_eq_mul, hr, mul_smul_comm, hx g] }
  have hE : (⊤ : Submodule (MonoidAlgebra k W) (MonoidAlgebra k W)) ≤ E := by
    rw [← IsSemisimpleModule.sSup_simples_eq_top (MonoidAlgebra k W) (MonoidAlgebra k W)]
    refine sSup_le fun S hS x hx g => ?_
    have := hno S inferInstance inferInstance hS g ⟨x, hx⟩
    exact congrArg Subtype.val this
  obtain ⟨g, hg⟩ := exists_ne (1 : W)
  have h1 : MonoidAlgebra.of k W g * 1 = 1 := hE (Submodule.mem_top (x := (1 : MonoidAlgebra k W))) g
  rw [mul_one, ← map_one (MonoidAlgebra.of k W)] at h1
  exact hg (MonoidAlgebra.of_injective h1)

end grp

end OMA.P471755

open OMA.P471755 in
theorem OMA.solution : type_of% @OMA.S_mo_471755.main := by
  intro l hl k K _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P D _ _ _ _ _ _
    exact ⟨fun F hF X => fwd (k := k) (K := K) hl.out.ne_zero F X,
      fun G hG Y => bwd (k := k) (K := K) hl.out.ne_zero G Y⟩
  · intro W _ _
    haveI : NeZero (Nat.card W : K) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
    exact ⟨fun h => nonss h, inferInstance⟩
  · intro W _ _ hc hW V _ _ hV
    exact simpleTrivial hc hW V hV
  · intro W _ _ _
    exact exNontriv
