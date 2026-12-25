import OMAStatements.S_mo_429001
import Mathlib

open OMA.S_mo_429001

private lemma ext_part :
    ∀ (A B C : GradedAb.{u}) (f : ∀ n, A.G n →+ B.G n) (g : ∀ n, B.G n →+ C.G n),
      (∀ n, Function.Injective (f n)) →
      (∀ n, Function.Surjective (g n)) →
      (∀ n, (g n).ker = (f n).range) →
      DegFinite A → DegFinite C →
      DegFinite B ∧ (∀ n, Nat.card (B.G n) = Nat.card (A.G n) * Nat.card (C.G n)) := by
  intro A B C f g hf hg hker hA hC
  have hcard : ∀ n, Finite (B.G n) ∧ Nat.card (B.G n) = Nat.card (A.G n) * Nat.card (C.G n) := by
    intro n
    letI : Finite (A.G n) := hA n
    letI : Finite (C.G n) := hC n
    have hq : B.G n ⧸ (g n).ker ≃+ C.G n :=
      QuotientAddGroup.quotientKerEquivOfSurjective (g n) (hg n)
    have hkr : (g n).ker ≃+ A.G n := by
      rw [hker n]
      exact (AddEquiv.ofBijective (f n).rangeRestrict
        ⟨fun x y h => hf n (congrArg Subtype.val h), (f n).rangeRestrict_surjective⟩).symm
    haveI : Finite (g n).ker := Finite.of_equiv (A.G n) hkr.symm.toEquiv
    haveI : Finite (B.G n ⧸ (g n).ker) := Finite.of_equiv (C.G n) hq.symm.toEquiv
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (g n).ker.toSubgroup
    have heq : Nat.card (B.G n) = Nat.card (B.G n ⧸ (g n).ker) * Nat.card (g n).ker :=
      AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (g n).ker
    have hfinB : Finite (B.G n) := by
      haveI : Finite ((B.G n ⧸ (g n).ker) × (g n).ker) := inferInstance
      let s : C.G n → B.G n := fun c => Classical.choose (hg n c)
      have hs : ∀ c, g n (s c) = c := fun c => Classical.choose_spec (hg n c)
      refine Finite.of_injective
        (fun b : B.G n => (g n b, (⟨b - s (g n b), by
          rw [AddMonoidHom.mem_ker, map_sub, hs, sub_self]⟩ : (g n).ker))) ?_
      intro b₁ b₂ h
      have h1 : g n b₁ = g n b₂ := congrArg Prod.fst h
      have h2 : b₁ - s (g n b₁) = b₂ - s (g n b₂) := congrArg (fun p => p.2.1) h
      rw [h1] at h2
      exact sub_left_injective h2
    refine ⟨hfinB, ?_⟩
    rw [heq, Nat.card_congr hq.toEquiv, Nat.card_congr hkr.toEquiv, mul_comm]
  exact ⟨fun n => (hcard n).1, fun n => (hcard n).2⟩

private lemma retract_part :
    ∀ (d : ℕ) (A B : GradedAb.{u}) (i : ∀ n, A.G n →+ B.G n) (r : ∀ n, B.G n →+ A.G n)
      (pB : Periodicity B d),
      (∀ n a, r n (i n a) = a) →
      (∀ n b, pB.shift n (i n (r n b)) = i (n + d) (r (n + d) (pB.shift n b))) →
      DegFinite B → DegFinite A ∧ Nonempty (Periodicity A d) := by
  intro d A B i r pB hri hcomm hB
  refine ⟨fun n => ?_, ?_⟩
  · letI : Finite (B.G n) := hB n
    exact Finite.of_injective (i n) (fun a₁ a₂ h => by
      have := congrArg (r n) h; simpa [hri] using this)
  · refine ⟨⟨fun n =>
      { toFun := fun a => r (n + d) (pB.shift n (i n a))
        invFun := fun a => r n ((pB.shift n).symm (i (n + d) a))
        left_inv := fun a => by
          change r n ((pB.shift n).symm (i (n + d) (r (n + d) (pB.shift n (i n a))))) = a
          rw [← hcomm n (i n a), hri n a, (pB.shift n).symm_apply_apply, hri n a]
        right_inv := fun a => by
          change r (n + d) (pB.shift n (i n (r n ((pB.shift n).symm (i (n + d) a))))) = a
          have h := hcomm n ((pB.shift n).symm (i (n + d) a))
          rw [(pB.shift n).apply_symm_apply, hri (n + d) a] at h
          rw [h, hri (n + d) a]
        map_add' := fun a₁ a₂ => by simp }⟩⟩

private lemma zpow_mem_graded {R : Type u} [Ring R] {A : ℤ → AddSubgroup R} {d : ℕ}
    (h : IsPeriodicFiniteGradedComm A d) (u : Rˣ)
    (hu : (u : R) ∈ A (d : ℤ)) (hu' : ((u⁻¹ : Rˣ) : R) ∈ A (-(d : ℤ))) :
    ∀ k : ℤ, ((u ^ k : Rˣ) : R) ∈ A (k * (d : ℤ)) := by
  intro k
  induction k using Int.induction_on with
  | zero =>
    simpa using h.graded_one
  | succ n ih =>
    have hmul : ((u ^ ((n : ℤ) + 1) : Rˣ) : R) = ((u ^ (n : ℤ) : Rˣ) : R) * (u : R) := by
      rw [zpow_add, zpow_one]; rfl
    rw [hmul, show ((n : ℤ) + 1) * (d : ℤ) = (n : ℤ) * (d : ℤ) + (d : ℤ) by ring]
    exact h.graded_mul ih hu
  | pred n ih =>
    have hmul : ((u ^ (-(n : ℤ) - 1) : Rˣ) : R) = ((u ^ (-(n : ℤ)) : Rˣ) : R) * ((u⁻¹ : Rˣ) : R) := by
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one]; rfl
    rw [hmul, show (-(n : ℤ) - 1) * (d : ℤ) = -(n : ℤ) * (d : ℤ) + (-(d : ℤ)) by ring]
    exact h.graded_mul ih hu'

private lemma noeth_part :
    ∀ {R : Type u} [Ring R] (A : ℤ → AddSubgroup R) (d : ℕ),
      IsPeriodicFiniteGradedComm A d →
      IsNoetherianRing R ∧ IsNoetherianRing Rᵐᵒᵖ := by
  intro R _ A d h
  rcases h.period_unit with ⟨u, hu, hu'⟩
  -- Every element of A (2 * m) is central in R
  have hcentral_even : ∀ (m : ℤ) (a : R), a ∈ A (2 * m) → ∀ x : R, a * x = x * a := by
    intro m a ha x
    let cent : AddSubgroup R :=
      { carrier := { y : R | a * y = y * a }
        zero_mem' := by simp
        add_mem' := fun {y z} hy hz => by
          change a * (y + z) = (y + z) * a
          rw [mul_add, add_mul, hy, hz]
        neg_mem' := fun {y} hy => by
          change a * (-y) = (-y) * a
          rw [mul_neg, neg_mul, hy] }
    have hle : ⨆ n : ℤ, A n ≤ cent := by
      refine iSup_le fun n y hy => ?_
      change a * y = y * a
      rw [h.graded_comm ha hy]
      have heven : Even ((2 * m) * n).natAbs := by
        rw [show (2 * m) * n = 2 * (m * n) by ring]
        exact even_iff_two_dvd.mpr (by
          have : (2 : ℤ) ∣ 2 * (m * n) := ⟨m * n, rfl⟩
          exact_mod_cast Int.natAbs_dvd_natAbs.mpr this)
      rw [heven.neg_one_pow, one_zsmul]
    have hmem : x ∈ cent := by
      apply hle
      rw [h.graded_span]
      trivial
    exact hmem
  -- R0 = A 0 as a finite commutative central subring
  let R0 : Subring R :=
    { carrier := (A 0 : Set R)
      mul_mem' := fun ha hb => by simpa using h.graded_mul ha hb
      one_mem' := h.graded_one
      add_mem' := fun ha hb => (A 0).add_mem ha hb
      zero_mem' := (A 0).zero_mem
      neg_mem' := fun ha => (A 0).neg_mem ha }
  letI : CommRing R0 :=
    { (inferInstance : Ring R0) with
      mul_comm := fun a b => Subtype.ext (hcentral_even 0 a.1 (by simpa using a.2) b.1) }
  haveI : Finite R0 := h.deg_finite 0
  haveI : IsNoetherianRing R0 := inferInstance
  -- Central unit v = u^2 of degree 2d
  let v : Rˣ := u ^ 2
  have hv_mem : (v : R) ∈ A (2 * (d : ℤ)) := by
    have := h.graded_mul hu hu
    simpa [v, sq, two_mul] using this
  have hvi_mem : ((v⁻¹ : Rˣ) : R) ∈ A (2 * (-(d : ℤ))) := by
    have := h.graded_mul hu' hu'
    simpa [v, sq, mul_inv_rev, two_mul] using this
  have hv_cent : ∀ x : R, (v : R) * x = x * (v : R) := hcentral_even d v hv_mem
  have hvi_cent : ∀ x : R, ((v⁻¹ : Rˣ) : R) * x = x * ((v⁻¹ : Rˣ) : R) :=
    hcentral_even (-d) _ hvi_mem
  have hvzpow_mem : ∀ k : ℤ, ((v ^ k : Rˣ) : R) ∈ A (k * (2 * (d : ℤ))) := by
    intro k
    have hvpow : v ^ k = u ^ (2 * k) := by
      change (u ^ (2 : ℤ)) ^ k = u ^ (2 * k)
      rw [← zpow_mul]
    rw [hvpow, show k * (2 * (d : ℤ)) = (2 * k) * (d : ℤ) by ring]
    exact zpow_mem_graded h u hu hu' (2 * k)
  have hvzpow_cent : ∀ k : ℤ, ∀ x : R, ((v ^ k : Rˣ) : R) * x = x * ((v ^ k : Rˣ) : R) := by
    intro k x
    have : k * (2 * (d : ℤ)) = 2 * (k * (d : ℤ)) := by ring
    exact hcentral_even (k * d) _ (this ▸ hvzpow_mem k) x
  -- Ring hom ψ : MvPolynomial (Fin 2) R0 →+* R into the center of R
  let S := MvPolynomial (Fin 2) R0
  have : IsNoetherianRing S := inferInstance
  let centR : Subring R := Subring.center R
  have hR0_cent : ∀ r : R0, r.1 ∈ centR := fun r =>
    Subring.mem_center_iff.mpr fun x => (hcentral_even 0 r.1 (by simpa using r.2) x).symm
  have hv_centR : (v : R) ∈ centR := Subring.mem_center_iff.mpr fun x => (hv_cent x).symm
  have hvi_centR : ((v⁻¹ : Rˣ) : R) ∈ centR := Subring.mem_center_iff.mpr fun x => (hvi_cent x).symm
  let fR0c : R0 →+* centR :=
    { toFun := fun r => ⟨r.1, hR0_cent r⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ψc : S →+* centR := MvPolynomial.eval₂Hom fR0c ![⟨(v : R), hv_centR⟩, ⟨((v⁻¹ : Rˣ) : R), hvi_centR⟩]
  let ψ : S →+* R := centR.subtype.comp ψc
  have hψ_cent : ∀ s : S, ∀ x : R, ψ s * x = x * ψ s := fun s x =>
    (Subring.mem_center_iff.mp (ψc s).2 x).symm
  -- Algebra structure on R over S via ψ
  letI algSR : Algebra S R := RingHom.toAlgebra' ψ hψ_cent
  -- Finite generating set T = ⋃_{r < 2d} A r
  let T : Set R := ⋃ r : Fin (2 * d), (A (r.1 : ℤ) : Set R)
  have hT_fin : T.Finite := by
    refine Set.finite_iUnion fun r => ?_
    have : Finite (A (r.1 : ℤ)) := h.deg_finite (r.1 : ℤ)
    exact Set.toFinite _
  -- Every v^k lies in range ψ
  have hv_in_range : ∀ k : ℤ, ∃ s : S, ψ s = ((v ^ k : Rˣ) : R) := by
    intro k
    induction k using Int.induction_on with
    | zero => exact ⟨1, by simp⟩
    | succ n _ =>
      refine ⟨MvPolynomial.X 0 ^ (n + 1), ?_⟩
      change (centR.subtype (ψc (MvPolynomial.X 0 ^ (n + 1)))) = ((v ^ ((n : ℤ) + 1) : Rˣ) : R)
      rw [map_pow, MvPolynomial.eval₂Hom_X']
      change (v : R) ^ (n + 1) = ((v ^ ((n + 1 : ℕ) : ℤ) : Rˣ) : R)
      rw [zpow_natCast]; rfl
    | pred n _ =>
      refine ⟨MvPolynomial.X 1 ^ (n + 1), ?_⟩
      have : ((v ^ (-(n : ℤ) - 1) : Rˣ) : R) = ((v⁻¹ : Rˣ) : R) ^ (n + 1) := by
        rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
        simp
      change (centR.subtype (ψc (MvPolynomial.X 1 ^ (n + 1)))) = _
      rw [map_pow, MvPolynomial.eval₂Hom_X', this]; rfl
  -- Every element of R lies in Submodule.span S T
  have hspan_top : Submodule.span S T = ⊤ := by
    have hle : ⨆ n : ℤ, A n ≤ (Submodule.span S T).toAddSubgroup := by
      refine iSup_le fun n x hx => ?_
      change x ∈ Submodule.span S T
      have h2d_pos : (0 : ℤ) < 2 * (d : ℤ) := by have := h.pos_d; omega
      let q : ℤ := n / (2 * (d : ℤ))
      let r : ℤ := n % (2 * (d : ℤ))
      have hr_nn : 0 ≤ r := Int.emod_nonneg n (ne_of_gt h2d_pos)
      have hr_lt : r < 2 * (d : ℤ) := Int.emod_lt_of_pos n h2d_pos
      have hn_eq : q * (2 * (d : ℤ)) + r = n := by
        linarith [Int.emod_add_mul_ediv n (2 * (d : ℤ))]
      let t : R := ((v ^ (-q) : Rˣ) : R) * x
      have ht_mem : t ∈ A r := by
        have := h.graded_mul (hvzpow_mem (-q)) hx
        have hidx : -q * (2 * (d : ℤ)) + n = r := by linarith
        rwa [hidx] at this
      have hr_nat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nn
      have hr_fin : r.toNat < 2 * d := by omega
      have ht_T : t ∈ T := by
        refine Set.mem_iUnion.mpr ⟨⟨r.toNat, hr_fin⟩, ?_⟩
        change t ∈ A (r.toNat : ℤ)
        rwa [hr_nat]
      rcases hv_in_range q with ⟨s, hs⟩
      have hx_eq : s • t = x := by
        change ψ s * (((v ^ (-q) : Rˣ) : R) * x) = x
        rw [hs, ← mul_assoc]
        have : ((v ^ q : Rˣ) : R) * ((v ^ (-q) : Rˣ) : R) = 1 := by
          exact_mod_cast Units.val_mul (v ^ q) (v ^ (-q)) |>.symm.trans (by simp)
        rw [this, one_mul]
      rw [← hx_eq]
      exact Submodule.smul_mem _ s (Submodule.subset_span ht_T)
    ext x
    constructor
    · intro _; trivial
    · intro _
      have : x ∈ (Submodule.span S T).toAddSubgroup := by
        apply hle; rw [h.graded_span]; trivial
      exact this
  letI : Module.Finite S R := ⟨by rw [← hspan_top]; exact Submodule.fg_def.mpr ⟨T, hT_fin, rfl⟩⟩
  have hnoethSR : IsNoetherian S R := isNoetherian_of_isNoetherianRing_of_finite S R
  -- Left Noetherian: every left ideal of R is an S-submodule
  have hleft : IsNoetherianRing R := by
    rw [isNoetherianRing_iff_ideal_fg]
    intro I
    let IS : Submodule S R :=
      { carrier := I
        add_mem' := fun ha hb => I.add_mem ha hb
        zero_mem' := I.zero_mem
        smul_mem' := fun s x hx => I.mul_mem_left (ψ s) hx }
    rcases hnoethSR.noetherian IS with ⟨G, hG⟩
    refine ⟨G, le_antisymm ?_ ?_⟩
    · rw [Ideal.span_le]
      intro x hx
      have : x ∈ IS := by rw [← hG]; exact Submodule.subset_span hx
      exact this
    · intro x hx
      have : x ∈ Submodule.span S (G : Set R) := by rw [hG]; exact hx
      refine Submodule.span_induction (p := fun y _ => y ∈ Ideal.span (G : Set R))
        (fun y hy => Ideal.subset_span hy)
        (Ideal.span (G : Set R)).zero_mem
        (fun a b _ _ ha hb => (Ideal.span (G : Set R)).add_mem ha hb)
        (fun s a _ ha => by
          change ψ s * a ∈ Ideal.span (G : Set R)
          exact (Ideal.span (G : Set R)).mul_mem_left (ψ s) ha) this
  -- Right Noetherian: every left ideal of Rᵐᵒᵖ is an S-submodule of R
  have hright : IsNoetherianRing Rᵐᵒᵖ := by
    classical
    rw [isNoetherianRing_iff_ideal_fg]
    intro I
    let IS : Submodule S R :=
      { carrier := { x : R | MulOpposite.op x ∈ I }
        add_mem' := fun ha hb => by
          change MulOpposite.op (_ + _) ∈ I
          rw [MulOpposite.op_add]; exact I.add_mem ha hb
        zero_mem' := by change MulOpposite.op 0 ∈ I; simp [I.zero_mem]
        smul_mem' := fun s x hx => by
          change MulOpposite.op (ψ s * x) ∈ I
          rw [hψ_cent s x, MulOpposite.op_mul]
          exact I.mul_mem_left (MulOpposite.op (ψ s)) hx }
    rcases hnoethSR.noetherian IS with ⟨G, hG⟩
    refine ⟨G.image MulOpposite.op, le_antisymm ?_ ?_⟩
    · rw [Ideal.span_le]
      intro y hy
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy
      rcases hy with ⟨x, hx, rfl⟩
      have : x ∈ IS := by rw [← hG]; exact Submodule.subset_span hx
      exact this
    · intro y hy
      have hx : MulOpposite.unop y ∈ Submodule.span S (G : Set R) := by
        rw [hG]; change MulOpposite.op (MulOpposite.unop y) ∈ I; simpa using hy
      have hmem : MulOpposite.op (MulOpposite.unop y) ∈ Ideal.span ((G.image MulOpposite.op : Finset Rᵐᵒᵖ) : Set Rᵐᵒᵖ) := by
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb => by rw [MulOpposite.op_add]; exact (Ideal.span _).add_mem ha hb)
          (fun s a _ ha => by
            change MulOpposite.op (ψ s * a) ∈ Ideal.span _
            rw [hψ_cent s a, MulOpposite.op_mul]
            exact (Ideal.span _).mul_mem_left (MulOpposite.op (ψ s)) ha) hx
        intro z hz
        exact Ideal.subset_span (by
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
          exact ⟨z, hz, rfl⟩)
      simpa using hmem
  exact ⟨hleft, hright⟩

theorem OMA.solution : type_of% @OMA.S_mo_429001.main :=
  ⟨ext_part, retract_part, noeth_part⟩
