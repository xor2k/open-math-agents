import OMAStatements.S_mo_297737
import Mathlib.RingTheory.Fintype
import Mathlib.GroupTheory.OrderOfElement

open OMA.S_mo_297737
namespace OrderProof
variable {R : Type} [CommRing R] (O : Subring R)

lemma inside {x : R} (h : x ∈ conductorIdeal O) : x ∈ O := by
  simpa using h 1

lemma absorb (I : Ideal O) {x : R} (hx : x ∈ Ideal.map O.subtype I) :
    ∀ c ∈ conductorIdeal O, ∃ y ∈ I, (y : R) = c * x := by
  change x ∈ Submodule.span R (O.subtype '' (I : Set O)) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    intro c hc
    let d : O := ⟨c, inside O hc⟩
    exact ⟨d * z, I.mul_mem_left d hz, rfl⟩
  | zero => exact fun c _ => ⟨0, I.zero_mem, (mul_zero c).symm⟩
  | add x y _ _ ih jh =>
    intro c hc
    obtain ⟨a, ha, ea⟩ := ih c hc
    obtain ⟨b, hb, eb⟩ := jh c hc
    exact ⟨a + b, I.add_mem ha hb, by rw [mul_add, ← ea, ← eb]; rfl⟩
  | smul a x _ ih =>
    intro c hc
    rw [smul_eq_mul, ← mul_assoc]
    exact ih _ ((conductorIdeal O).mul_mem_right a hc)

lemma extend (I : Ideal O) (h : I ⊔ conductorSubIdeal O = ⊤) :
    Ideal.map O.subtype I ⊔ conductorIdeal O = ⊤ ∧
    Ideal.comap O.subtype (Ideal.map O.subtype I) = I ∧
    Nonempty (O ⧸ I ≃+* R ⧸ Ideal.map O.subtype I) ∧
    Nat.card (O ⧸ I) = Nat.card (R ⧸ Ideal.map O.subtype I) := by
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp h)
  let J := Ideal.map O.subtype I
  have ha' : (a : R) ∈ J := Ideal.mem_map_of_mem O.subtype ha
  have hb' : (b : R) ∈ conductorIdeal O := hb
  have e' : (a : R) + b = 1 := congrArg Subtype.val e
  have eq : Ideal.comap O.subtype J = I := by
    refine le_antisymm ?_ (fun _ hx => Ideal.mem_map_of_mem O.subtype hx)
    intro x hx
    obtain ⟨y, hy, ey⟩ := absorb O I (x := x.val) hx b hb'
    have ey' : y = b * x := Subtype.ext ey
    rw [ey'] at hy
    simpa [e] using (show (a + b) * x ∈ I by
      rw [add_mul]; exact I.add_mem (I.mul_mem_right x ha) hy)
  refine ⟨(Ideal.eq_top_iff_one _).mpr (Submodule.mem_sup.mpr ⟨_, ha', _, hb', e'⟩), eq, ?_⟩
  let f := Ideal.quotientMap J O.subtype eq.ge
  have sur : Function.Surjective f := by
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨Ideal.Quotient.mk I ⟨b.val * r, hb' r⟩, ?_⟩
    change Ideal.Quotient.mk J (b.val * r) = Ideal.Quotient.mk J r
    apply Ideal.Quotient.eq.mpr
    rw [show b.val * r - r = -(a.val * r) by
      rw [eq_sub_of_add_eq e']; ring]
    exact J.neg_mem (J.mul_mem_right r ha')
  let u := RingEquiv.ofBijective f ⟨Ideal.quotientMap_injective' eq.le, sur⟩
  exact ⟨⟨u⟩, Nat.card_congr u.toEquiv⟩

lemma contract (J : Ideal R) (h : J ⊔ conductorIdeal O = ⊤) :
    Ideal.comap O.subtype J ⊔ conductorSubIdeal O = ⊤ ∧
    Ideal.map O.subtype (Ideal.comap O.subtype J) = J := by
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp h)
  let d : O := ⟨b, inside O hb⟩
  have ha' : 1 - d ∈ Ideal.comap O.subtype J := by
    change (1 : R) - b ∈ J
    rwa [← e, add_sub_cancel_right]
  refine ⟨(Ideal.eq_top_iff_one _).mpr (Submodule.mem_sup.mpr
    ⟨_, ha', d, hb, sub_add_cancel _ _⟩), le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl) ?_⟩
  intro x hx
  let K := Ideal.map O.subtype (Ideal.comap O.subtype J)
  have h₁ : a ∈ K := by
    rw [eq_sub_of_add_eq e]
    exact Ideal.mem_map_of_mem O.subtype ha'
  have h₂ : b * x ∈ K :=
    Ideal.mem_map_of_mem O.subtype (I := Ideal.comap O.subtype J)
      (x := ⟨b * x, hb x⟩) (J.mul_mem_left b hx)
  simpa [← add_mul, e] using K.add_mem (K.mul_mem_right x h₁) h₂

lemma units :
    MonoidHom.ker (Units.map (Ideal.Quotient.mk (conductorIdeal O)).toMonoidHom) ≤
      unitSubgroup O ∧
    (Finite (R ⧸ conductorIdeal O)ˣ →
      (unitSubgroup O).FiniteIndex ∧
      (unitSubgroup O).index ∣ Nat.card (R ⧸ conductorIdeal O)ˣ) := by
  let f := Units.map (Ideal.Quotient.mk (conductorIdeal O)).toMonoidHom
  have one : ∀ u ∈ f.ker, (u : R) ∈ O := by
    intro u hu
    have e : Ideal.Quotient.mk (conductorIdeal O) u.val =
        Ideal.Quotient.mk (conductorIdeal O) 1 := congrArg Units.val (show f u = 1 from hu)
    simpa using O.add_mem (inside O (Ideal.Quotient.eq.mp e)) O.one_mem
  have le : f.ker ≤ unitSubgroup O := fun u hu => ⟨one u hu, one _ (f.ker.inv_mem hu)⟩
  refine ⟨le, fun hf => ?_⟩
  have dvd := Subgroup.index_dvd_of_le le
  rw [Subgroup.index_ker] at dvd
  have d := dvd.trans f.range.card_subgroup_dvd_card
  exact ⟨⟨ne_zero_of_dvd_ne_zero Nat.card_pos.ne' d⟩, d⟩

lemma mult (I : Ideal O) :
    O ≤ multiplierRing O I ∧
    (∀ a : O, (∀ r : R, r * (a : R) = 0 → r = 0) →
      I = Ideal.span {a} → multiplierRing O I = O) := by
  have le : O ≤ multiplierRing O I := fun r hr x hx =>
    ⟨(⟨r, hr⟩ : O) * x, I.mul_mem_left _ hx, rfl⟩
  refine ⟨le, fun a ha e => le_antisymm ?_ le⟩
  intro r hr
  obtain ⟨y, hy, ey⟩ := hr a (by rw [e]; exact Ideal.subset_span (by simp))
  rw [e, Ideal.mem_span_singleton] at hy
  obtain ⟨z, rfl⟩ := hy
  have eq : r = z.val := sub_eq_zero.mp (ha _ (by
    rw [sub_mul, ey, Subring.coe_mul, mul_comm]; exact sub_self _))
  exact eq.symm ▸ z.property

lemma full : multiplierRing O (conductorSubIdeal O) = ⊤ := by
  apply top_unique
  intro r _ x hx
  have h := (conductorIdeal O).mul_mem_left r (show x.val ∈ conductorIdeal O from hx)
  exact ⟨⟨_, inside O h⟩, h, rfl⟩

lemma idx {A : Type} [AddCommGroup A] (m : ℕ) [NeZero m]
    (H : AddSubgroup A) (f : A →+ ZMod m) (sur : Function.Surjective f)
    (ker : ∀ x, x ∈ H ↔ f x = 0) : H.index = m := by
  have e : H = f.ker := by ext x; exact ker x
  rw [e, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr sur,
    Nat.card_congr (AddSubgroup.topEquiv (G := ZMod m)).toEquiv,
    Nat.card_eq_fintype_card, ZMod.card]

abbrev E := EisensteinInt

lemma coord (m : ℕ) (x : E) :
    x ∈ conductorIdeal (eisensteinOrder m) ↔ (m : ℤ) ∣ x.re ∧ (m : ℤ) ∣ x.im := by
  constructor
  · intro h
    have hi : (m : ℤ) ∣ x.im := inside _ h
    have hd : (m : ℤ) ∣ x.re * 1 + x.im * 0 - x.im * 1 := h ⟨0, 1⟩
    exact ⟨by simpa using dvd_add hd hi, hi⟩
  · rintro ⟨hr, hi⟩ y
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_left hr y.im)
      (dvd_mul_of_dvd_left hi y.re)) (dvd_mul_of_dvd_left hi y.im)

lemma castE (m : ℕ) : (m : E) = ⟨m, 0⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.cast_succ, ih, Nat.cast_succ]
    exact congrArg₂ EisensteinInt.mk rfl (add_zero _)

lemma spanE (m : ℕ) :
    conductorIdeal (eisensteinOrder m) = Ideal.span {(m : E)} := by
  ext x
  rw [coord, Ideal.mem_span_singleton, castE]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, ?_⟩
    cases x
    refine congrArg₂ EisensteinInt.mk ?_ ?_
    · change _ = (m : ℤ) * a - 0 * b
      simpa using ha
    · change _ = (m : ℤ) * b + 0 * a - 0 * b
      simpa using hb
  · rintro ⟨⟨a,b⟩, rfl⟩
    change (m : ℤ) ∣ (m : ℤ) * a - 0 * b ∧ (m : ℤ) ∣ (m : ℤ) * b + 0 * a - 0 * b
    simp

lemma imIndex (m : ℕ) [NeZero m] : (eisensteinOrder m).toAddSubgroup.index = m := by
  let f : E →+ ZMod m :=
    { toFun := fun x => x.im
      map_zero' := Int.cast_zero
      map_add' := fun x y => Int.cast_add x.im y.im }
  apply idx m _ f
  · intro z
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨⟨0, a⟩, rfl⟩
  · exact fun x => (ZMod.intCast_zmod_eq_zero_iff_dvd x.im m).symm

lemma reIndex (m : ℕ) [NeZero m] :
    Nat.card (eisensteinOrder m ⧸ conductorSubIdeal (eisensteinOrder m)) = m := by
  let f : eisensteinOrder m →+ ZMod m :=
    { toFun := fun x => x.val.re
      map_zero' := Int.cast_zero
      map_add' := fun x y => Int.cast_add x.val.re y.val.re }
  change (conductorSubIdeal (eisensteinOrder m)).toAddSubgroup.index = m
  apply idx m _ f
  · intro z
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨⟨⟨a, 0⟩, dvd_zero _⟩, rfl⟩
  · intro x
    change x.val ∈ conductorIdeal (eisensteinOrder m) ↔ (x.val.re : ZMod m) = 0
    rw [coord, ZMod.intCast_zmod_eq_zero_iff_dvd,
      and_iff_left (show (m : ℤ) ∣ x.val.im from x.property)]

lemma small (A : Type) [CommRing A] (h : 1 < Nat.card A) :
    0 < Nat.card Aˣ ∧ Nat.card Aˣ < Nat.card A := by
  let : Finite A := Nat.finite_of_card_ne_zero (by omega)
  let : Nontrivial A := by
    by_contra! hs
    let := Fintype.ofFinite A
    rw [Nat.card_eq_fintype_card] at h
    exact (not_le.mpr h) (Fintype.card_le_one_iff_subsingleton.mpr hs)
  exact ⟨Nat.card_pos, natCard_units_lt A⟩

lemma last :
    (unitSubgroup (eisensteinOrder 2)).index = 3 ∧
    Nat.card (E ⧸ conductorIdeal (eisensteinOrder 2))ˣ = 3 ∧
    Nat.card (eisensteinOrder 2 ⧸ conductorSubIdeal (eisensteinOrder 2))ˣ = 1 := by
  let S := eisensteinOrder 2
  have h : Nat.card (S ⧸ conductorSubIdeal S) = 2 := reIndex 2
  have k : Nat.card (E ⧸ conductorIdeal S) = 4 := by
    have le : (conductorIdeal S).toAddSubgroup ≤ S.toAddSubgroup := fun _ hx => inside S hx
    exact (AddSubgroup.relIndex_mul_index le).symm.trans
      (congrArg₂ Nat.mul h (imIndex 2))
  obtain ⟨p, q⟩ := small _ (show 1 < Nat.card (E ⧸ conductorIdeal S) by omega)
  obtain ⟨s, t⟩ := small _ (show 1 < Nat.card (S ⧸ conductorSubIdeal S) by omega)
  have hf : Finite (E ⧸ conductorIdeal S)ˣ := Nat.finite_of_card_ne_zero p.ne'
  obtain ⟨hi, hd⟩ := (units S).2 hf
  have hn := hi.index_ne_zero
  have bound := Nat.le_of_dvd p hd
  let w : Eˣ := ⟨⟨0, 1⟩, ⟨-1, -1⟩, by decide, by decide⟩
  have hw := (unitSubgroup S).pow_index_mem w
  have low : 3 ≤ (unitSubgroup S).index := by
    by_contra hl
    have cases' : (unitSubgroup S).index = 1 ∨ (unitSubgroup S).index = 2 := by omega
    rcases cases' with e | e
    · rw [e, pow_one] at hw
      exact (by decide : ¬ (2 : ℤ) ∣ 1) hw.1
    · rw [e, pow_two] at hw
      exact (by decide : ¬ (2 : ℤ) ∣ -1) hw.1
  change (unitSubgroup S).index = 3 ∧ Nat.card (E ⧸ conductorIdeal S)ˣ = 3 ∧
    Nat.card (S ⧸ conductorSubIdeal S)ˣ = 1
  omega

end OrderProof

open OrderProof

theorem OMA.solution : type_of% @OMA.S_mo_297737.main := by
  refine ⟨?_, fun _ _ O => extend O, fun _ _ O => contract O,
    fun _ _ O => units O, fun _ _ O => mult O, ?_, last⟩
  · intro R _ O h
    refine ⟨h.index_ne_zero, fun r => ?_⟩
    rw [← nsmul_eq_mul]
    exact O.toAddSubgroup.nsmul_index_mem r
  · intro m hm
    let : NeZero m := ⟨by omega⟩
    refine ⟨imIndex m, spanE m, reIndex m, full _, ?_⟩
    rw [full]
    intro e
    have h := imIndex m
    rw [← e] at h
    change (⊤ : AddSubgroup E).index = m at h
    rw [AddSubgroup.index_top] at h
    omega
