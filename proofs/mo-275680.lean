import OMAStatements.S_mo_275680

namespace OMA.P_mo_275680

open OMA.S_mo_275680

section Part1_GroupoidGerbe

def conjAut (X : SmallGroupoid) {x y : X.Obj} (f : X.Hom x y) :
    letI : Group (X.Hom x x) := autGroup X x
    letI : Group (X.Hom y y) := autGroup X y
    X.Hom x x ≃* X.Hom y y :=
  letI : Group (X.Hom x x) := autGroup X x
  letI : Group (X.Hom y y) := autGroup X y
  { toFun := fun g => X.comp (X.comp f g) (X.inv f)
    invFun := fun h => X.comp (X.comp (X.inv f) h) f
    left_inv := fun g => by
      dsimp only
      rw [X.comp_assoc (X.inv f) (X.comp f g) (X.inv f),
          X.comp_assoc (X.inv f) f g, X.inv_comp, X.id_comp,
          ← X.comp_assoc g (X.inv f) f, X.inv_comp, X.comp_id]
    right_inv := fun h => by
      dsimp only
      rw [X.comp_assoc f (X.comp (X.inv f) h) f,
          X.comp_assoc f (X.inv f) h, X.comp_inv, X.id_comp,
          ← X.comp_assoc h f (X.inv f), X.comp_inv, X.comp_id]
    map_mul' := fun g₁ g₂ => by
      change X.comp (X.comp f (X.comp g₁ g₂)) (X.inv f) =
        X.comp (X.comp (X.comp f g₁) (X.inv f)) (X.comp (X.comp f g₂) (X.inv f))
      rw [X.comp_assoc (X.comp (X.comp f g₁) (X.inv f)) (X.comp f g₂) (X.inv f),
          ← X.comp_assoc (X.comp f g₁) (X.inv f) (X.comp f g₂),
          X.comp_assoc (X.inv f) f g₂, X.inv_comp, X.id_comp,
          ← X.comp_assoc f g₁ g₂] }

lemma part1 :
    (∀ (X : SmallGroupoid) (x y : X.Obj) (f : X.Hom x y),
      letI : Group (X.Hom x x) := autGroup X x
      letI : Group (X.Hom y y) := autGroup X y
      Nonempty (X.Hom x x ≃* X.Hom y y)) ∧
    (∀ (X : SmallGroupoid) (α : Type)
      (K : ∀ (G : Type) [Group G], α),
      (∀ (G H : Type) [Group G] [Group H], Nonempty (G ≃* H) → K G = K H) →
      ∃! stalkK : OrbitSpace X → α,
        ∀ x : X.Obj,
          letI : Group (X.Hom x x) := autGroup X x
          stalkK (Quotient.mk (orbitSetoid X) x) = K (X.Hom x x)) ∧
    (∀ (G M : Type) [Group G] [MulAction G M],
      (∀ x y : M, orbitRel (actionGroupoid G M) x y ↔ ∃ g : G, g • x = y) ∧
      (∀ x : M,
        letI : Group ((actionGroupoid G M).Hom x x) := autGroup (actionGroupoid G M) x
        Nonempty ((actionGroupoid G M).Hom x x ≃* MulAction.stabilizer G x))) := by
  refine ⟨fun X x y f => ⟨conjAut X f⟩, ?_, ?_⟩
  · intro X α K hK
    let f : X.Obj → α := fun x =>
      letI : Group (X.Hom x x) := autGroup X x
      K (X.Hom x x)
    have hwd : ∀ x y : X.Obj, (orbitSetoid X).r x y → f x = f y := by
      rintro x y ⟨g⟩
      letI : Group (X.Hom x x) := autGroup X x
      letI : Group (X.Hom y y) := autGroup X y
      exact hK (X.Hom x x) (X.Hom y y) ⟨conjAut X g⟩
    refine ⟨Quotient.lift f hwd, fun x => rfl, ?_⟩
    intro g hg
    funext q
    induction q using Quotient.ind with
    | _ x => exact hg x
  · intro G M _ _
    refine ⟨?_, ?_⟩
    · intro x y
      constructor
      · rintro ⟨⟨g, hg⟩⟩; exact ⟨g, hg⟩
      · rintro ⟨g, hg⟩; exact ⟨⟨g, hg⟩⟩
    · intro x
      letI : Group ((actionGroupoid G M).Hom x x) := autGroup (actionGroupoid G M) x
      exact ⟨{
        toFun := fun g => ⟨g.1, g.2⟩
        invFun := fun g => ⟨g.1, g.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }⟩

end Part1_GroupoidGerbe

section Part2_SpectralSequence

lemma F_antitone (C : FilteredComplex) {p₁ p₂ : ℤ} (h : p₁ ≤ p₂) :
    letI : AddCommGroup C.M := C.addCommGroup
    C.F p₂ ≤ C.F p₁ := by
  let : AddCommGroup C.M := C.addCommGroup
  have hstep : ∀ k : ℕ, C.F (p₁ + k) ≤ C.F p₁ := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have heq : p₁ + (m + 1 : ℕ) = (p₁ + m) + 1 := by omega
      rw [heq]
      exact le_trans (C.F_anti (p₁ + m)) ih
  have hk : p₁ + ((p₂ - p₁).toNat : ℤ) = p₂ := by omega
  rw [← hk]
  exact hstep (p₂ - p₁).toNat

lemma ssB_le_ssZ (C : FilteredComplex) (r : ℕ) (p q : ℤ) :
    letI : AddCommGroup C.M := C.addCommGroup
    ssB C r p q ≤ ssZ C r p q := by
  let : AddCommGroup C.M := C.addCommGroup
  refine sup_le ?_ ?_
  · intro x hx
    unfold ssBim at hx
    split_ifs at hx with hr
    · rw [AddSubgroup.mem_bot.mp hx]
      exact (ssZ C r p q).zero_mem
    · rcases hx with ⟨⟨y, ⟨hydeg, _⟩, rfl⟩, hxFp⟩
      refine ⟨⟨?_, hxFp⟩, ?_⟩
      · have hdeg : C.d y ∈ C.deg ((p + q - 1) + 1) := C.d_deg (p + q - 1) y hydeg
        have heq : p + q - 1 + 1 = p + q := by omega
        rwa [heq] at hdeg
      · change C.d (C.d y) ∈ C.F (p + r)
        rw [C.d_sq]
        exact (C.F (p + r)).zero_mem
  · intro x hx
    unfold ssZprev at hx
    split_ifs at hx with hr
    · subst hr
      rcases hx with ⟨hxdeg, hxFp1⟩
      have hxFp : x ∈ C.F p := C.F_anti p hxFp1
      refine ⟨⟨hxdeg, hxFp⟩, ?_⟩
      change C.d x ∈ C.F (p + (0 : ℕ))
      simpa using C.d_F p x hxFp
    · rcases hx with ⟨⟨hxdeg, hxFp1⟩, hxd⟩
      have h1 : (p + 1) + (q - 1) = p + q := by omega
      have h2 : (p + 1) + ((r - 1 : ℕ) : ℤ) = p + (r : ℤ) := by omega
      rw [h1] at hxdeg
      change C.d x ∈ C.F ((p + 1) + ((r - 1 : ℕ) : ℤ)) at hxd
      rw [h2] at hxd
      exact ⟨⟨hxdeg, C.F_anti p hxFp1⟩, hxd⟩

lemma d_mem_ssZ_next (C : FilteredComplex) (r : ℕ) (p q : ℤ) {x : C.M}
    (hx : letI : AddCommGroup C.M := C.addCommGroup; x ∈ ssZ C r p q) :
    letI : AddCommGroup C.M := C.addCommGroup
    C.d x ∈ ssZ C r (p + r) (q - r + 1) := by
  let : AddCommGroup C.M := C.addCommGroup
  rcases hx with ⟨⟨hxdeg, _⟩, hxd⟩
  refine ⟨⟨?_, hxd⟩, ?_⟩
  · have hdeg := C.d_deg (p + q) x hxdeg
    have heq : p + q + 1 = (p + r) + (q - r + 1) := by omega
    rwa [heq] at hdeg
  · change C.d (C.d x) ∈ C.F ((p + r) + r)
    rw [C.d_sq]
    exact (C.F ((p + r) + r)).zero_mem

lemma d_mem_ssB_next (C : FilteredComplex) (r : ℕ) (p q : ℤ) {x : C.M}
    (hx : letI : AddCommGroup C.M := C.addCommGroup; x ∈ ssB C r p q) :
    letI : AddCommGroup C.M := C.addCommGroup
    C.d x ∈ ssB C r (p + r) (q - r + 1) := by
  let : AddCommGroup C.M := C.addCommGroup
  rcases AddSubgroup.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
  rw [map_add]
  have hdu : C.d u = 0 := by
    unfold ssBim at hu
    split_ifs at hu with hr
    · rw [AddSubgroup.mem_bot.mp hu, map_zero]
    · rcases hu with ⟨⟨y, _, rfl⟩, _⟩
      exact C.d_sq y
  rw [hdu, zero_add]
  unfold ssZprev at hv
  split_ifs at hv with hr
  · subst hr
    apply AddSubgroup.mem_sup_right
    unfold ssZprev
    simp only [↓reduceIte, Nat.cast_zero, add_zero, sub_zero]
    exact ⟨by rw [← add_assoc]; exact C.d_deg (p + q) v hv.1, C.d_F (p + 1) v hv.2⟩
  · apply AddSubgroup.mem_sup_left
    unfold ssBim
    simp only [hr, ↓reduceIte]
    rcases hv with ⟨⟨hvdeg, hvFp1⟩, hvd⟩
    have h1 : (p + 1) + (q - 1) = (p + r) + (q - r + 1) - 1 := by omega
    have h2 : p + 1 = (p + r) - r + 1 := by omega
    have h3 : (p + 1) + ((r - 1 : ℕ) : ℤ) = p + r := by omega
    rw [h1] at hvdeg
    rw [h2] at hvFp1
    change C.d v ∈ C.F ((p + 1) + ((r - 1 : ℕ) : ℤ)) at hvd
    rw [h3] at hvd
    exact ⟨⟨v, ⟨hvdeg, hvFp1⟩, rfl⟩, hvd⟩

def ssDiff (C : FilteredComplex) (r : ℕ) (p q : ℤ) :
    letI : AddCommGroup (ssE C r p q) := ssEAddCommGroup C r p q
    letI : AddCommGroup (ssE C r (p + r) (q - r + 1)) :=
      ssEAddCommGroup C r (p + r) (q - r + 1)
    ssE C r p q →+ ssE C r (p + r) (q - r + 1) :=
  letI : AddCommGroup C.M := C.addCommGroup
  letI : AddCommGroup (ssE C r p q) := ssEAddCommGroup C r p q
  letI : AddCommGroup (ssE C r (p + r) (q - r + 1)) :=
    ssEAddCommGroup C r (p + r) (q - r + 1)
  let dZ : ssZ C r p q →+ ssZ C r (p + r) (q - r + 1) :=
    { toFun := fun x => ⟨C.d x.1, d_mem_ssZ_next C r p q x.2⟩
      map_zero' := Subtype.ext (map_zero C.d)
      map_add' := fun x y => Subtype.ext (map_add C.d x.1 y.1) }
  let comp : ssZ C r p q →+ ssE C r (p + r) (q - r + 1) :=
    (QuotientAddGroup.mk' ((ssB C r (p + r) (q - r + 1)).addSubgroupOf
      (ssZ C r (p + r) (q - r + 1)))).comp dZ
  QuotientAddGroup.lift ((ssB C r p q).addSubgroupOf (ssZ C r p q)) comp (fun x hx =>
    (QuotientAddGroup.eq_zero_iff (dZ x)).mpr (d_mem_ssB_next C r p q hx))

lemma ssDiff_sq (C : FilteredComplex) (r : ℕ) (p q : ℤ) (x : ssE C r p q) :
    ssDiff C r (p + r) (q - r + 1) (ssDiff C r p q x) =
      (letI : AddCommGroup (ssE C r (p + r + r) (q - r + 1 - r + 1)) :=
        ssEAddCommGroup C r (p + r + r) (q - r + 1 - r + 1)
       0) := by
  let : AddCommGroup C.M := C.addCommGroup
  let : AddCommGroup (ssE C r p q) := ssEAddCommGroup C r p q
  let : AddCommGroup (ssE C r (p + r) (q - r + 1)) := ssEAddCommGroup C r (p + r) (q - r + 1)
  let : AddCommGroup (ssE C r (p + r + r) (q - r + 1 - r + 1)) :=
    ssEAddCommGroup C r (p + r + r) (q - r + 1 - r + 1)
  refine QuotientAddGroup.induction_on x ?_
  intro z
  refine (QuotientAddGroup.eq_zero_iff
    (⟨C.d (C.d z.1), d_mem_ssZ_next C r (p + r) (q - r + 1) (d_mem_ssZ_next C r p q z.2)⟩ :
      ssZ C r (p + r + r) (q - r + 1 - r + 1))).mpr ?_
  change C.d (C.d z.1) ∈ ssB C r (p + r + r) (q - r + 1 - r + 1)
  rw [C.d_sq]
  exact (ssB C r (p + r + r) (q - r + 1 - r + 1)).zero_mem

lemma ssZ_succ_le (C : FilteredComplex) (r : ℕ) (p q : ℤ) :
    letI : AddCommGroup C.M := C.addCommGroup
    ssZ C (r + 1) p q ≤ ssZ C r p q := by
  let : AddCommGroup C.M := C.addCommGroup
  intro x hx
  refine ⟨hx.1, ?_⟩
  change C.d x ∈ C.F (p + (r : ℤ))
  have hle : p + (r : ℤ) ≤ p + ((r + 1 : ℕ) : ℤ) := by omega
  exact F_antitone C hle hx.2

lemma ssBim_le_succ (C : FilteredComplex) (r : ℕ) (p q : ℤ) :
    letI : AddCommGroup C.M := C.addCommGroup
    ssBim C r p q ≤ ssBim C (r + 1) p q := by
  let : AddCommGroup C.M := C.addCommGroup
  intro x hx
  unfold ssBim at hx ⊢
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  split_ifs at hx with hr
  · rw [AddSubgroup.mem_bot.mp hx]
    exact AddSubgroup.zero_mem _
  · rcases hx with ⟨⟨y, ⟨hydeg, hyF⟩, rfl⟩, hxFp⟩
    have hle : p - ((r + 1 : ℕ) : ℤ) + 1 ≤ p - (r : ℤ) + 1 := by omega
    exact ⟨⟨y, ⟨hydeg, F_antitone C hle hyF⟩, rfl⟩, hxFp⟩

lemma ssHomologyEquiv (C : FilteredComplex) (r : ℕ) (p q : ℤ) :
    letI : AddCommGroup (ssE C (r + 1) (p + r) (q - r + 1)) :=
      ssEAddCommGroup C (r + 1) (p + r) (q - r + 1)
    letI : AddCommGroup (ssE C r p q) := ssEAddCommGroup C r p q
    letI : AddCommGroup (ssE C r (p + r) (q - r + 1)) :=
      ssEAddCommGroup C r (p + r) (q - r + 1)
    letI : AddCommGroup (ssE C r (p + r + r) (q - r + 1 - r + 1)) :=
      ssEAddCommGroup C r (p + r + r) (q - r + 1 - r + 1)
    Nonempty (ssE C (r + 1) (p + r) (q - r + 1) ≃+
      (ssDiff C r (p + r) (q - r + 1)).ker ⧸
        (ssDiff C r p q).range.addSubgroupOf (ssDiff C r (p + r) (q - r + 1)).ker) := by
  let : AddCommGroup C.M := C.addCommGroup
  set P : ℤ := p + r
  set Q : ℤ := q - r + 1
  let : AddCommGroup (ssE C (r + 1) P Q) := ssEAddCommGroup C (r + 1) P Q
  let : AddCommGroup (ssE C r p q) := ssEAddCommGroup C r p q
  let : AddCommGroup (ssE C r P Q) := ssEAddCommGroup C r P Q
  let : AddCommGroup (ssE C r (P + r) (Q - r + 1)) :=
    ssEAddCommGroup C r (P + r) (Q - r + 1)
  have hmem_ker : ∀ x : ssZ C (r + 1) P Q,
      (QuotientAddGroup.mk (⟨x.1, ssZ_succ_le C r P Q x.2⟩ : ssZ C r P Q) : ssE C r P Q) ∈
        (ssDiff C r P Q).ker := by
    intro x
    refine (QuotientAddGroup.eq_zero_iff
      (⟨C.d x.1, d_mem_ssZ_next C r P Q (ssZ_succ_le C r P Q x.2)⟩ :
        ssZ C r (P + r) (Q - r + 1))).mpr ?_
    change C.d x.1 ∈ ssB C r (P + r) (Q - r + 1)
    apply AddSubgroup.mem_sup_right
    unfold ssZprev
    split_ifs with hr
    · subst hr
      simp only [Nat.cast_zero, add_zero, sub_zero]
      exact ⟨by rw [← add_assoc]; exact C.d_deg (P + Q) x.1 x.2.1.1, by simpa using x.2.2⟩
    · have h1 : P + Q + 1 = (P + r + 1) + (Q - r + 1 - 1) := by omega
      have h2 : P + ((r + 1 : ℕ) : ℤ) = P + r + 1 := by omega
      have hdeg := C.d_deg (P + Q) x.1 x.2.1.1
      rw [h1] at hdeg
      have hF : C.d x.1 ∈ C.F (P + r + 1) := by
        have hx2 := x.2.2
        change C.d x.1 ∈ C.F (P + ((r + 1 : ℕ) : ℤ)) at hx2
        rwa [h2] at hx2
      refine ⟨⟨hdeg, hF⟩, ?_⟩
      change C.d (C.d x.1) ∈ C.F ((P + r + 1) + ((r - 1 : ℕ) : ℤ))
      rw [C.d_sq]
      exact (C.F _).zero_mem
  let φ : ssZ C (r + 1) P Q →+ (ssDiff C r P Q).ker :=
    { toFun := fun x => ⟨QuotientAddGroup.mk ⟨x.1, ssZ_succ_le C r P Q x.2⟩, hmem_ker x⟩
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  let Ψ : ssZ C (r + 1) P Q →+
      (ssDiff C r P Q).ker ⧸ (ssDiff C r p q).range.addSubgroupOf (ssDiff C r P Q).ker :=
    (QuotientAddGroup.mk' ((ssDiff C r p q).range.addSubgroupOf (ssDiff C r P Q).ker)).comp φ
  have hsurj : Function.Surjective Ψ := by
    intro z
    refine QuotientAddGroup.induction_on z ?_
    rintro ⟨qE, hqE⟩
    refine QuotientAddGroup.induction_on qE (fun x hx => ?_) hqE
    change (QuotientAddGroup.mk (⟨C.d x.1, _⟩ : ssZ C r (P + r) (Q - r + 1)) :
      ↥(ssZ C r (P + r) (Q - r + 1)) ⧸
        (ssB C r (P + r) (Q - r + 1)).addSubgroupOf (ssZ C r (P + r) (Q - r + 1))) = 0 at hx
    rw [QuotientAddGroup.eq_zero_iff] at hx
    change C.d x.1 ∈ ssB C r (P + r) (Q - r + 1) at hx
    rcases AddSubgroup.mem_sup.mp hx with ⟨u, hu, v, hv, huv⟩
    by_cases hr : r = 0
    · subst hr
      unfold ssBim at hu
      simp only [↓reduceIte, AddSubgroup.mem_bot] at hu
      unfold ssZprev at hv
      simp only [↓reduceIte, Nat.cast_zero, add_zero, sub_zero] at hv
      have hdx : C.d x.1 ∈ C.F (P + 1) := by
        rw [← huv, hu, zero_add]
        exact hv.2
      have hx1 : x.1 ∈ ssZ C 1 P Q := ⟨x.2.1, by simpa using hdx⟩
      refine ⟨⟨x.1, hx1⟩, ?_⟩
      rfl
    · unfold ssBim at hu
      simp only [hr, ↓reduceIte] at hu
      rcases hu with ⟨⟨y, ⟨hydeg, hyF⟩, rfl⟩, hdyF⟩
      unfold ssZprev at hv
      simp only [hr, ↓reduceIte] at hv
      have hdeg_y : y ∈ C.deg (P + Q) := by
        have heq : (P + r) + (Q - r + 1) - 1 = P + Q := by omega
        rwa [heq] at hydeg
      have hF_y : y ∈ C.F (P + 1) := by
        have heq : (P + r) - r + 1 = P + 1 := by omega
        rwa [heq] at hyF
      have hy_B : y ∈ ssB C r P Q := by
        apply AddSubgroup.mem_sup_right
        unfold ssZprev
        simp only [hr, ↓reduceIte]
        have h1 : P + Q = (P + 1) + (Q - 1) := by omega
        have h2 : P + (r : ℤ) = (P + 1) + ((r - 1 : ℕ) : ℤ) := by omega
        rw [h1] at hdeg_y
        rw [h2] at hdyF
        exact ⟨⟨hdeg_y, hF_y⟩, hdyF⟩
      have hx'_mem : x.1 - y ∈ ssZ C (r + 1) P Q := by
        refine ⟨⟨(C.deg (P + Q)).sub_mem x.2.1.1 hdeg_y,
                 (C.F P).sub_mem x.2.1.2 (C.F_anti P hF_y)⟩, ?_⟩
        change C.d (x.1 - y) ∈ C.F (P + ((r + 1 : ℕ) : ℤ))
        rw [map_sub]
        have hsub : C.d x.1 - C.d y = v := by
          rw [← huv]
          abel
        rw [hsub]
        have heq : P + ((r + 1 : ℕ) : ℤ) = P + r + 1 := by omega
        rw [heq]
        exact hv.1.2
      refine ⟨⟨x.1 - y, hx'_mem⟩, ?_⟩
      change QuotientAddGroup.mk (φ ⟨x.1 - y, hx'_mem⟩) =
        QuotientAddGroup.mk ⟨QuotientAddGroup.mk x, _⟩
      congr 1
      apply Subtype.ext
      change (QuotientAddGroup.mk (⟨x.1 - y, _⟩ : ssZ C r P Q) : ssE C r P Q) =
        QuotientAddGroup.mk x
      rw [QuotientAddGroup.eq]
      change -(x.1 - y) + x.1 ∈ ssB C r P Q
      have heq : -(x.1 - y) + x.1 = y := by abel
      rw [heq]
      exact hy_B
  have hker : Ψ.ker = (ssB C (r + 1) P Q).addSubgroupOf (ssZ C (r + 1) P Q) := by
    ext x
    constructor
    · intro hx
      change QuotientAddGroup.mk (φ x) = 0 at hx
      rw [QuotientAddGroup.eq_zero_iff] at hx
      rcases hx with ⟨qw, hqw⟩
      refine QuotientAddGroup.induction_on qw (fun w hw => ?_) hqw
      change (QuotientAddGroup.mk (⟨C.d w.1, _⟩ : ssZ C r P Q) : ssE C r P Q) =
        QuotientAddGroup.mk ⟨x.1, ssZ_succ_le C r P Q x.2⟩ at hw
      rw [QuotientAddGroup.eq] at hw
      change -C.d w.1 + x.1 ∈ ssB C r P Q at hw
      rcases AddSubgroup.mem_sup.mp hw with ⟨u, hu, v, hv, huv⟩
      change x.1 ∈ ssB C (r + 1) P Q
      have hx_eq : x.1 = (C.d w.1 + u) + v := by
        have h1 : x.1 - C.d w.1 = u + v := by
          rw [huv]
          abel
        calc x.1 = C.d w.1 + (x.1 - C.d w.1) := by abel
          _ = C.d w.1 + (u + v) := by rw [h1]
          _ = (C.d w.1 + u) + v := by abel
      rw [hx_eq]
      refine AddSubgroup.add_mem_sup ?_ ?_
      · refine (ssBim C (r + 1) P Q).add_mem ?_ (ssBim_le_succ C r P Q hu)
        unfold ssBim
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have h1 : p + q = P + Q - 1 := by omega
        have h2 : p = P - ((r + 1 : ℕ) : ℤ) + 1 := by omega
        have hwdeg : w.1 ∈ C.deg (P + Q - 1) := by rw [← h1]; exact w.2.1.1
        have hwF : w.1 ∈ C.F (P - ((r + 1 : ℕ) : ℤ) + 1) := by rw [← h2]; exact w.2.1.2
        exact ⟨⟨w.1, ⟨hwdeg, hwF⟩, rfl⟩, w.2.2⟩
      · unfold ssZprev
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        have hv_degF : v ∈ C.deg ((P + 1) + (Q - 1)) ∧ v ∈ C.F (P + 1) := by
          unfold ssZprev at hv
          split_ifs at hv with hr
          · have h1 : P + Q = (P + 1) + (Q - 1) := by omega
            rwa [← h1]
          · exact hv.1
        refine ⟨hv_degF, ?_⟩
        change C.d v ∈ C.F ((P + 1) + (r : ℤ))
        have hdu : C.d u = 0 := by
          unfold ssBim at hu
          split_ifs at hu with hr
          · rw [AddSubgroup.mem_bot.mp hu, map_zero]
          · rcases hu with ⟨⟨y, _, rfl⟩, _⟩
            exact C.d_sq y
        have hdv : C.d v = C.d x.1 := by
          have h := congrArg C.d hx_eq
          rw [map_add, map_add, C.d_sq, hdu, add_zero, zero_add] at h
          exact h.symm
        rw [hdv]
        have h2 : (P + 1) + (r : ℤ) = P + ((r + 1 : ℕ) : ℤ) := by omega
        rw [h2]
        exact x.2.2
    · intro hx
      change x.1 ∈ ssB C (r + 1) P Q at hx
      rcases AddSubgroup.mem_sup.mp hx with ⟨u, hu, v, hv, huv⟩
      unfold ssBim at hu
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hu
      rcases hu with ⟨⟨w, ⟨hwdeg, hwF⟩, rfl⟩, hdwF⟩
      have hw_mem : w ∈ ssZ C r p q := by
        have h1 : P + Q - 1 = p + q := by omega
        have h2 : P - ((r + 1 : ℕ) : ℤ) + 1 = p := by omega
        rw [h1] at hwdeg
        rw [h2] at hwF
        exact ⟨⟨hwdeg, hwF⟩, hdwF⟩
      have hv_B : v ∈ ssB C r P Q := by
        apply AddSubgroup.mem_sup_right
        unfold ssZprev at hv ⊢
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] at hv
        split_ifs with hr
        · have h1 : (P + 1) + (Q - 1) = P + Q := by omega
          exact ⟨by rw [← h1]; exact hv.1.1, hv.1.2⟩
        · exact ssZ_succ_le C (r - 1) (P + 1) (Q - 1) (by
            have hsr : r - 1 + 1 = r := by omega
            rwa [hsr])
      change QuotientAddGroup.mk (φ x) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      refine ⟨QuotientAddGroup.mk ⟨w, hw_mem⟩, ?_⟩
      change (QuotientAddGroup.mk (⟨C.d w, _⟩ : ssZ C r P Q) : ssE C r P Q) =
        QuotientAddGroup.mk ⟨x.1, ssZ_succ_le C r P Q x.2⟩
      rw [QuotientAddGroup.eq]
      change -C.d w + x.1 ∈ ssB C r P Q
      have heq : -C.d w + x.1 = v := by
        rw [← huv]
        abel
      rw [heq]
      exact hv_B
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective Ψ hsurj)⟩

lemma ssBoundedConvergence (C : FilteredComplex) (a b : ℤ)
    (ha : letI : AddCommGroup C.M := C.addCommGroup; ∀ n : ℤ, C.deg n ≤ C.F a)
    (hb : letI : AddCommGroup C.M := C.addCommGroup; C.F b = ⊥)
    (r : ℕ) (p q : ℤ) (hr1 : 1 ≤ r) (hbr : b ≤ p + r) (har : p - r + 1 ≤ a) :
    letI : AddCommGroup (ssE C r p q) := ssEAddCommGroup C r p q
    letI : AddCommGroup (totalH C (p + q)) := totalHAddCommGroup C (p + q)
    Nonempty (ssE C r p q ≃+
      filtH C p (p + q) ⧸ (filtH C (p + 1) (p + q)).addSubgroupOf (filtH C p (p + q))) := by
  let : AddCommGroup C.M := C.addCommGroup
  let : AddCommGroup (ssE C r p q) := ssEAddCommGroup C r p q
  let : AddCommGroup (totalH C (p + q)) := totalHAddCommGroup C (p + q)
  have hr0 : r ≠ 0 := by omega
  have hZ_ker : ∀ x : ssZ C r p q, C.d x.1 = 0 := by
    intro x
    have h1 : C.d x.1 ∈ C.F b := F_antitone C hbr x.2.2
    rw [hb] at h1
    exact AddSubgroup.mem_bot.mp h1
  let qH : ↥(C.deg (p + q) ⊓ C.d.ker) →+ totalH C (p + q) :=
    QuotientAddGroup.mk' (((C.deg (p + q - 1)).map C.d).addSubgroupOf (C.deg (p + q) ⊓ C.d.ker))
  let φ : ssZ C r p q →+ filtH C p (p + q) :=
    { toFun := fun x =>
        ⟨qH ⟨x.1, ⟨x.2.1.1, hZ_ker x⟩⟩,
         ⟨⟨x.1, ⟨x.2.1.1, hZ_ker x⟩⟩, x.2.1.2, rfl⟩⟩
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  let Ψ : ssZ C r p q →+
      filtH C p (p + q) ⧸ (filtH C (p + 1) (p + q)).addSubgroupOf (filtH C p (p + q)) :=
    (QuotientAddGroup.mk' ((filtH C (p + 1) (p + q)).addSubgroupOf (filtH C p (p + q)))).comp φ
  have hsurj : Function.Surjective Ψ := by
    intro z
    refine QuotientAddGroup.induction_on z ?_
    rintro ⟨h, ⟨⟨x, hxdeg, hxker⟩, hxFp, rfl⟩⟩
    have hxZ : x ∈ ssZ C r p q := by
      refine ⟨⟨hxdeg, hxFp⟩, ?_⟩
      change C.d x ∈ C.F (p + r)
      rw [hxker]
      exact (C.F (p + r)).zero_mem
    exact ⟨⟨x, hxZ⟩, rfl⟩
  have hker : Ψ.ker = (ssB C r p q).addSubgroupOf (ssZ C r p q) := by
    ext x
    constructor
    · intro hx
      change QuotientAddGroup.mk (φ x) = 0 at hx
      rw [QuotientAddGroup.eq_zero_iff] at hx
      rcases hx with ⟨⟨y, hydeg, hyker⟩, hyFp1, hyq⟩
      have hdiff : QuotientAddGroup.mk (⟨y, ⟨hydeg, hyker⟩⟩ : ↥(C.deg (p + q) ⊓ C.d.ker)) =
          QuotientAddGroup.mk ⟨x.1, ⟨x.2.1.1, hZ_ker x⟩⟩ := hyq
      rw [QuotientAddGroup.eq] at hdiff
      change -y + x.1 ∈ (C.deg (p + q - 1)).map C.d at hdiff
      rcases hdiff with ⟨w, hwdeg, hdw⟩
      change x.1 ∈ ssB C r p q
      have hx_eq : x.1 = C.d w + y := by
        calc x.1 = (-y + x.1) + y := by abel
          _ = C.d w + y := by rw [hdw]
      rw [hx_eq]
      refine AddSubgroup.add_mem_sup ?_ ?_
      · unfold ssBim
        simp only [hr0, ↓reduceIte]
        have hwF : w ∈ C.F (p - r + 1) := F_antitone C har (ha (p + q - 1) hwdeg)
        have hdwFp : C.d w ∈ C.F p := by
          rw [hdw]
          exact (C.F p).add_mem ((C.F p).neg_mem (C.F_anti p hyFp1)) x.2.1.2
        exact ⟨⟨w, ⟨hwdeg, hwF⟩, rfl⟩, hdwFp⟩
      · unfold ssZprev
        simp only [hr0, ↓reduceIte]
        have h1 : p + q = (p + 1) + (q - 1) := by omega
        rw [h1] at hydeg
        refine ⟨⟨hydeg, hyFp1⟩, ?_⟩
        change C.d y ∈ C.F ((p + 1) + ((r - 1 : ℕ) : ℤ))
        rw [hyker]
        exact (C.F _).zero_mem
    · intro hx
      change x.1 ∈ ssB C r p q at hx
      rcases AddSubgroup.mem_sup.mp hx with ⟨u, hu, v, hv, huv⟩
      unfold ssBim at hu
      simp only [hr0, ↓reduceIte] at hu
      rcases hu with ⟨⟨w, ⟨hwdeg, _⟩, rfl⟩, _⟩
      unfold ssZprev at hv
      simp only [hr0, ↓reduceIte] at hv
      have h1 : (p + 1) + (q - 1) = p + q := by omega
      have hvdeg : v ∈ C.deg (p + q) := by rw [← h1]; exact hv.1.1
      have hvker : C.d v = 0 := by
        have h2 : (p + 1) + ((r - 1 : ℕ) : ℤ) = p + r := by omega
        have hvd : C.d v ∈ C.F (p + r) := by
          have h := hv.2
          change C.d v ∈ C.F ((p + 1) + ((r - 1 : ℕ) : ℤ)) at h
          rwa [h2] at h
        have hvb : C.d v ∈ C.F b := F_antitone C hbr hvd
        rw [hb] at hvb
        exact AddSubgroup.mem_bot.mp hvb
      change QuotientAddGroup.mk (φ x) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      refine ⟨⟨v, ⟨hvdeg, hvker⟩⟩, hv.1.2, ?_⟩
      change (QuotientAddGroup.mk (⟨v, ⟨hvdeg, hvker⟩⟩ : ↥(C.deg (p + q) ⊓ C.d.ker)) : totalH C (p + q)) =
        QuotientAddGroup.mk ⟨x.1, ⟨x.2.1.1, hZ_ker x⟩⟩
      rw [QuotientAddGroup.eq]
      change -v + x.1 ∈ (C.deg (p + q - 1)).map C.d
      refine ⟨w, hwdeg, ?_⟩
      rw [← huv]
      abel
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective Ψ hsurj)⟩

end Part2_SpectralSequence

section Part3_CollapseAndEuler

lemma addEquiv_of_subsingleton {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Subsingleton A] [Subsingleton B] : Nonempty (A ≃+ B) :=
  ⟨{ toFun := fun _ => 0
     invFun := fun _ => 0
     left_inv := fun _ => Subsingleton.elim _ _
     right_inv := fun _ => Subsingleton.elim _ _
     map_add' := fun _ _ => (add_zero 0).symm }⟩

lemma parity_collapse (C : FilteredComplex)
    (hodd : ∀ p q : ℤ, (p + q) % 2 ≠ 0 → Subsingleton (ssE C 2 p q)) :
    ∀ (r : ℕ), 2 ≤ r → ∀ (p q : ℤ),
      letI : AddCommGroup (ssE C 2 p q) := ssEAddCommGroup C 2 p q
      letI : AddCommGroup (ssE C r p q) := ssEAddCommGroup C r p q
      Nonempty (ssE C 2 p q ≃+ ssE C r p q) := by
  have hodd_all : ∀ (k : ℕ) (p q : ℤ), (p + q) % 2 ≠ 0 → Subsingleton (ssE C (2 + k) p q) := by
    intro k
    induction k with
    | zero => exact hodd
    | succ m ih =>
      intro p q hpq
      obtain ⟨p₀, q₀, rfl, rfl⟩ :
          ∃ p₀ q₀ : ℤ, p = p₀ + ((2 + m : ℕ) : ℤ) ∧ q = q₀ - ((2 + m : ℕ) : ℤ) + 1 :=
        ⟨p - ((2 + m : ℕ) : ℤ), q + ((2 + m : ℕ) : ℤ) - 1, by omega, by omega⟩
      let : AddCommGroup (ssE C (2 + m + 1) (p₀ + (2 + m : ℕ)) (q₀ - (2 + m : ℕ) + 1)) :=
        ssEAddCommGroup C (2 + m + 1) (p₀ + (2 + m : ℕ)) (q₀ - (2 + m : ℕ) + 1)
      let : AddCommGroup (ssE C (2 + m) p₀ q₀) := ssEAddCommGroup C (2 + m) p₀ q₀
      let : AddCommGroup (ssE C (2 + m) (p₀ + (2 + m : ℕ)) (q₀ - (2 + m : ℕ) + 1)) :=
        ssEAddCommGroup C (2 + m) (p₀ + (2 + m : ℕ)) (q₀ - (2 + m : ℕ) + 1)
      let : AddCommGroup (ssE C (2 + m) (p₀ + (2 + m : ℕ) + (2 + m : ℕ))
          (q₀ - (2 + m : ℕ) + 1 - (2 + m : ℕ) + 1)) :=
        ssEAddCommGroup C (2 + m) (p₀ + (2 + m : ℕ) + (2 + m : ℕ))
          (q₀ - (2 + m : ℕ) + 1 - (2 + m : ℕ) + 1)
      rcases ssHomologyEquiv C (2 + m) p₀ q₀ with ⟨e⟩
      have : Subsingleton (ssE C (2 + m) (p₀ + (2 + m : ℕ)) (q₀ - (2 + m : ℕ) + 1)) :=
        ih (p₀ + (2 + m : ℕ)) (q₀ - (2 + m : ℕ) + 1) hpq
      have : Subsingleton (ssDiff C (2 + m) (p₀ + (2 + m : ℕ)) (q₀ - (2 + m : ℕ) + 1)).ker :=
        inferInstance
      have : Subsingleton (↥(ssDiff C (2 + m) (p₀ + (2 + m : ℕ)) (q₀ - (2 + m : ℕ) + 1)).ker ⧸
          (ssDiff C (2 + m) p₀ q₀).range.addSubgroupOf
            (ssDiff C (2 + m) (p₀ + (2 + m : ℕ)) (q₀ - (2 + m : ℕ) + 1)).ker) := by
        refine ⟨fun a b => ?_⟩
        refine QuotientAddGroup.induction_on a fun x => ?_
        refine QuotientAddGroup.induction_on b fun y => ?_
        rw [Subsingleton.elim x y]
      exact e.toEquiv.subsingleton
  have hstep_equiv : ∀ (k : ℕ) (p q : ℤ),
      letI : AddCommGroup (ssE C (2 + k) p q) := ssEAddCommGroup C (2 + k) p q
      letI : AddCommGroup (ssE C (2 + k + 1) p q) := ssEAddCommGroup C (2 + k + 1) p q
      Nonempty (ssE C (2 + k) p q ≃+ ssE C (2 + k + 1) p q) := by
    intro k p q
    obtain ⟨p₀, q₀, rfl, rfl⟩ :
        ∃ p₀ q₀ : ℤ, p = p₀ + ((2 + k : ℕ) : ℤ) ∧ q = q₀ - ((2 + k : ℕ) : ℤ) + 1 :=
      ⟨p - ((2 + k : ℕ) : ℤ), q + ((2 + k : ℕ) : ℤ) - 1, by omega, by omega⟩
    let : AddCommGroup (ssE C (2 + k) p₀ q₀) := ssEAddCommGroup C (2 + k) p₀ q₀
    let : AddCommGroup (ssE C (2 + k) (p₀ + (2 + k : ℕ)) (q₀ - (2 + k : ℕ) + 1)) :=
      ssEAddCommGroup C (2 + k) (p₀ + (2 + k : ℕ)) (q₀ - (2 + k : ℕ) + 1)
    let : AddCommGroup (ssE C (2 + k + 1) (p₀ + (2 + k : ℕ)) (q₀ - (2 + k : ℕ) + 1)) :=
      ssEAddCommGroup C (2 + k + 1) (p₀ + (2 + k : ℕ)) (q₀ - (2 + k : ℕ) + 1)
    let : AddCommGroup (ssE C (2 + k) (p₀ + (2 + k : ℕ) + (2 + k : ℕ))
        (q₀ - (2 + k : ℕ) + 1 - (2 + k : ℕ) + 1)) :=
      ssEAddCommGroup C (2 + k) (p₀ + (2 + k : ℕ) + (2 + k : ℕ))
        (q₀ - (2 + k : ℕ) + 1 - (2 + k : ℕ) + 1)
    by_cases hpq : (p₀ + (2 + k : ℕ) + (q₀ - (2 + k : ℕ) + 1)) % 2 ≠ 0
    · have := hodd_all k _ _ hpq
      have := hodd_all (k + 1) _ _ hpq
      exact addEquiv_of_subsingleton
    · push Not at hpq
      rcases ssHomologyEquiv C (2 + k) p₀ q₀ with ⟨e⟩
      have hsub_out : Subsingleton (ssE C (2 + k) (p₀ + (2 + k : ℕ) + (2 + k : ℕ))
          (q₀ - (2 + k : ℕ) + 1 - (2 + k : ℕ) + 1)) :=
        hodd_all k _ _ (by omega)
      have hsub_in : Subsingleton (ssE C (2 + k) p₀ q₀) :=
        hodd_all k _ _ (by omega)
      have hker_top : (ssDiff C (2 + k) (p₀ + (2 + k : ℕ)) (q₀ - (2 + k : ℕ) + 1)).ker = ⊤ := by
        ext x
        simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_top, iff_true]
        exact Subsingleton.elim _ _
      have him_bot : (ssDiff C (2 + k) p₀ q₀).range = ⊥ := by
        ext x
        simp only [AddMonoidHom.mem_range, AddSubgroup.mem_bot]
        constructor
        · rintro ⟨y, rfl⟩
          rw [Subsingleton.elim y 0, map_zero]
        · rintro rfl
          exact ⟨0, map_zero _⟩
      let e_top : ssE C (2 + k) (p₀ + (2 + k : ℕ)) (q₀ - (2 + k : ℕ) + 1) ≃+
          (ssDiff C (2 + k) (p₀ + (2 + k : ℕ)) (q₀ - (2 + k : ℕ) + 1)).ker :=
        { toFun := fun x => ⟨x, hker_top ▸ trivial⟩
          invFun := fun x => x.1
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl }
      have hbot_sub :
          (ssDiff C (2 + k) p₀ q₀).range.addSubgroupOf
            (ssDiff C (2 + k) (p₀ + (2 + k : ℕ)) (q₀ - (2 + k : ℕ) + 1)).ker = ⊥ := by
        rw [him_bot]
        ext x
        simp
      let e_quot : (ssDiff C (2 + k) (p₀ + (2 + k : ℕ)) (q₀ - (2 + k : ℕ) + 1)).ker ≃+
          ↥(ssDiff C (2 + k) (p₀ + (2 + k : ℕ)) (q₀ - (2 + k : ℕ) + 1)).ker ⧸
            (ssDiff C (2 + k) p₀ q₀).range.addSubgroupOf
              (ssDiff C (2 + k) (p₀ + (2 + k : ℕ)) (q₀ - (2 + k : ℕ) + 1)).ker :=
        (QuotientAddGroup.quotientBot.symm).trans
          (QuotientAddGroup.quotientAddEquivOfEq hbot_sub.symm)
      exact ⟨(e_top.trans e_quot).trans e.symm⟩
  intro r hr p q
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = 2 + k := ⟨r - 2, by omega⟩
  induction k with
  | zero =>
    let : AddCommGroup (ssE C 2 p q) := ssEAddCommGroup C 2 p q
    exact ⟨AddEquiv.refl _⟩
  | succ m ih =>
    let : AddCommGroup (ssE C 2 p q) := ssEAddCommGroup C 2 p q
    let : AddCommGroup (ssE C (2 + m) p q) := ssEAddCommGroup C (2 + m) p q
    let : AddCommGroup (ssE C (2 + (m + 1)) p q) := ssEAddCommGroup C (2 + (m + 1)) p q
    rcases ih (by omega) with ⟨e1⟩
    rcases hstep_equiv m p q with ⟨e2⟩
    exact ⟨e1.trans e2⟩

lemma paritySign_succ (n : ℤ) : paritySign (n + 1) = -paritySign n := by
  unfold paritySign
  split_ifs with h1 h2 h3
  · omega
  · ring
  · ring
  · omega

lemma euler_invariance (r : ℕ) (V : ℤ → ℤ → Type)
    [∀ p q, AddCommGroup (V p q)]
    [∀ p q, Module ℚ (V p q)]
    [∀ p q, FiniteDimensional ℚ (V p q)]
    (d : ∀ p q, V p q →ₗ[ℚ] V (p + r) (q - r + 1))
    (S : Finset (ℤ × ℤ))
    (hsupp : ∀ p q, (p, q) ∉ S → Subsingleton (V p q))
    (_hsq : ∀ p q (x : V p q), d (p + r) (q - r + 1) (d p q x) = 0) :
    ∑ pq ∈ S, paritySign (pq.1 + pq.2) *
      ((Module.finrank ℚ (LinearMap.ker (d pq.1 pq.2)) : ℤ) -
       (Module.finrank ℚ (LinearMap.range (d (pq.1 - r) (pq.2 + r - 1))) : ℤ)) =
    ∑ pq ∈ S, paritySign (pq.1 + pq.2) * (Module.finrank ℚ (V pq.1 pq.2) : ℤ) := by
  classical
  let R : ℤ × ℤ → ℤ := fun pq => (Module.finrank ℚ (LinearMap.range (d pq.1 pq.2)) : ℤ)
  let T : ℤ × ℤ → ℤ × ℤ := fun pq => (pq.1 + r, pq.2 - r + 1)
  let Tinv : ℤ × ℤ → ℤ × ℤ := fun pq => (pq.1 - r, pq.2 + r - 1)
  have hR_zero_dom : ∀ pq : ℤ × ℤ, pq ∉ S → R pq = 0 := by
    intro pq hpq
    haveI : Subsingleton (V pq.1 pq.2) := hsupp pq.1 pq.2 hpq
    haveI : Subsingleton (LinearMap.range (d pq.1 pq.2)) := by
      refine ⟨fun a b => ?_⟩
      rcases a with ⟨_, x, rfl⟩
      rcases b with ⟨_, y, rfl⟩
      apply Subtype.ext
      rw [Subsingleton.elim x y]
    simp [R, Module.finrank_zero_of_subsingleton]
  have hR_zero_cod : ∀ pq : ℤ × ℤ, T pq ∉ S → R pq = 0 := by
    intro pq hTpq
    haveI : Subsingleton (V (pq.1 + r) (pq.2 - r + 1)) := hsupp (pq.1 + r) (pq.2 - r + 1) hTpq
    haveI : Subsingleton (LinearMap.range (d pq.1 pq.2)) := inferInstance
    simp [R, Module.finrank_zero_of_subsingleton]
  have hker_eq : ∀ pq : ℤ × ℤ,
      (Module.finrank ℚ (LinearMap.ker (d pq.1 pq.2)) : ℤ) =
        (Module.finrank ℚ (V pq.1 pq.2) : ℤ) - R pq := by
    intro pq
    have hrn := LinearMap.finrank_range_add_finrank_ker (d pq.1 pq.2)
    have hrnZ : (Module.finrank ℚ (LinearMap.range (d pq.1 pq.2)) : ℤ) +
        (Module.finrank ℚ (LinearMap.ker (d pq.1 pq.2)) : ℤ) =
        (Module.finrank ℚ (V pq.1 pq.2) : ℤ) := by
      exact_mod_cast hrn
    dsimp only [R]
    omega
  have hsplit :
      ∑ pq ∈ S, paritySign (pq.1 + pq.2) *
        ((Module.finrank ℚ (LinearMap.ker (d pq.1 pq.2)) : ℤ) - R (Tinv pq)) =
      (∑ pq ∈ S, paritySign (pq.1 + pq.2) * (Module.finrank ℚ (V pq.1 pq.2) : ℤ)) -
      ((∑ pq ∈ S, paritySign (pq.1 + pq.2) * R pq) +
       (∑ pq ∈ S, paritySign (pq.1 + pq.2) * R (Tinv pq))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro pq _
    rw [hker_eq pq]
    ring
  have hcancel :
      (∑ pq ∈ S, paritySign (pq.1 + pq.2) * R pq) +
      (∑ pq ∈ S, paritySign (pq.1 + pq.2) * R (Tinv pq)) = 0 := by
    have h1 : ∑ pq ∈ S, paritySign (pq.1 + pq.2) * R pq =
        ∑ pq ∈ S.filter (fun pq => T pq ∈ S), paritySign (pq.1 + pq.2) * R pq := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ S) ?_
      intro pq hpq hnot
      have hTnot : T pq ∉ S := fun h => hnot (Finset.mem_filter.mpr ⟨hpq, h⟩)
      rw [hR_zero_cod pq hTnot, mul_zero]
    have h2 : ∑ pq ∈ S, paritySign (pq.1 + pq.2) * R (Tinv pq) =
        ∑ pq ∈ S.filter (fun pq => Tinv pq ∈ S), paritySign (pq.1 + pq.2) * R (Tinv pq) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ S) ?_
      intro pq hpq hnot
      have hTnot : Tinv pq ∉ S := fun h => hnot (Finset.mem_filter.mpr ⟨hpq, h⟩)
      rw [hR_zero_dom (Tinv pq) hTnot, mul_zero]
    rw [h1, h2]
    have hbij :
        ∑ pq ∈ S.filter (fun pq => Tinv pq ∈ S), paritySign (pq.1 + pq.2) * R (Tinv pq) =
        ∑ pq ∈ S.filter (fun pq => T pq ∈ S), -(paritySign (pq.1 + pq.2) * R pq) := by
      symm
      refine Finset.sum_bij (fun pq _ => T pq) ?_ ?_ ?_ ?_
      · intro pq hpq
        rcases Finset.mem_filter.mp hpq with ⟨hS, hTS⟩
        refine Finset.mem_filter.mpr ⟨hTS, ?_⟩
        have hinv : Tinv (T pq) = pq := by
          ext <;> dsimp [T, Tinv] <;> omega
        rwa [hinv]
      · intro a _ b _ hab
        have h1 : a.1 + r = b.1 + r := congrArg Prod.fst hab
        have h2 : a.2 - r + 1 = b.2 - r + 1 := congrArg Prod.snd hab
        ext <;> omega
      · intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hS, hinvS⟩
        refine ⟨Tinv b, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨hinvS, ?_⟩
          have hfwd : T (Tinv b) = b := by
            ext <;> dsimp [T, Tinv] <;> omega
          rwa [hfwd]
        · ext <;> dsimp [T, Tinv] <;> omega
      · intro pq _
        have hinv : Tinv (T pq) = pq := by
          ext <;> dsimp [T, Tinv] <;> omega
        have hsum : (T pq).1 + (T pq).2 = pq.1 + pq.2 + 1 := by
          dsimp [T]
          omega
        rw [hinv, hsum, paritySign_succ]
        ring
    rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]
  simpa [R, Tinv, hcancel] using hsplit

end Part3_CollapseAndEuler

end OMA.P_mo_275680

open OMA.S_mo_275680 OMA.P_mo_275680

theorem OMA.solution : type_of% @OMA.S_mo_275680.main :=
  ⟨part1,
   fun C =>
     ⟨fun r p q => ssB_le_ssZ C r p q,
      ⟨ssDiff C, ssDiff_sq C, ssHomologyEquiv C⟩,
      fun a b ha hb r p q hr1 hbr har => ssBoundedConvergence C a b ha hb r p q hr1 hbr har⟩,
   ⟨parity_collapse, euler_invariance⟩⟩
