import OMAStatements.S_mo_454060

/-!
For each prime `p`, a Sylow `p`-subgroup of a Fischer subgroup is Sylow in the
centralizer of the prime-to-`p` part of the Fitting subgroup. For a normal subgroup `M`,
coprime orders force every `p`-subgroup of a nilpotent overgroup of `J ∩ M` in `M` to lie
in that centralizer. Restricting the Sylow subgroups to `M` then gives maximality in `M`.
-/

open OMA.S_mo_454060

namespace OMA.Mo454060

open Subgroup
open scoped commutatorElement Pointwise

variable {G : Type*} [Group G]

private lemma nilpotent_of_le {A B : Subgroup G} (h : A ≤ B) [Group.IsNilpotent B] :
    Group.IsNilpotent A :=
  Group.nilpotent_of_mulEquiv (subgroupOfEquivOfLe h)

private lemma nilpotent_map {H : Type*} [Group H] {A : Subgroup G}
    [Group.IsNilpotent A] (f : G →* H) : Group.IsNilpotent (A.map f) :=
  Group.nilpotent_of_surjective (f.subgroupMap A) (f.subgroupMap_surjective A)

private lemma le_fitting {N : Subgroup G} (hn : N.Normal) (hN : Group.IsNilpotent N) :
    N ≤ fitting G := le_sSup ⟨hn, hN⟩

private instance fitting_normal : (fitting G).Normal :=
  Subgroup.sSup_normal _ fun _ h => h.1

/-- A subgroup containing a Sylow subgroup for each prime is the whole group. -/
private lemma le_of_sylows [Finite G] {A B : Subgroup G}
    (h : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p A), (P : Subgroup A).map A.subtype ≤ B) :
    A ≤ B := by
  rw [← subgroupOf_eq_top, ← index_eq_one]
  by_contra hn
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p A := default
  exact P.not_dvd_index (hd.trans (index_dvd_of_le (map_le_iff_le_comap.mp (h p P))))

-- The normal cores use the supremum construction of
-- ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R2.H2.
private def pCore (G : Type*) [Group G] (p : ℕ) : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ IsPGroup p N}

private instance pCore_normal (p : ℕ) : (pCore G p).Normal :=
  Subgroup.sSup_normal _ fun _ h => h.1

private lemma pCore_isPGroup {p : ℕ} [Fact p.Prime] : IsPGroup p (pCore G p) :=
  Sylow.sSup_of_normal _ (fun _ h => h.2) (fun _ h => h.1)

private lemma le_pCore {p : ℕ} {N : Subgroup G} (hn : N.Normal) (hN : IsPGroup p N) :
    N ≤ pCore G p := le_sSup ⟨hn, hN⟩

private instance pCore_characteristic {p : ℕ} [Fact p.Prime] : (pCore G p).Characteristic := by
  rw [characteristic_iff_map_le]
  intro e
  exact le_pCore (Normal.map inferInstance e.toMonoidHom e.surjective)
    (pCore_isPGroup.map e.toMonoidHom)

private lemma pCore_le_fitting [Finite G] {p : ℕ} [Fact p.Prime] :
    pCore G p ≤ fitting G := le_fitting inferInstance pCore_isPGroup.isNilpotent

private lemma fitting_le_subgroupOf_normal [Finite G] (M : Subgroup G) [M.Normal] :
    fitting M ≤ (fitting G).subgroupOf M := by
  apply sSup_le
  rintro N ⟨hN, hNnil⟩
  apply le_of_sylows
  intro p _ P
  have := P.characteristic_of_normal (inferInstance : P.Normal)
  let S := (P : Subgroup N).map N.subtype
  have hS : S ≤ pCore M p := le_pCore inferInstance (P.isPGroup'.map N.subtype)
  have hO : (pCore M p).map M.subtype ≤ fitting G :=
    le_fitting inferInstance (pCore_isPGroup.map M.subtype).isNilpotent
  exact hS.trans (map_le_iff_le_comap.mp hO)

/-- In a solvable group the centralizer of the Fitting subgroup lies in that subgroup. -/
private lemma centralizer_fitting_le [Group.IsSolvable G] :
    centralizer (fitting G : Set G) ≤ fitting G := by
  let C := centralizer (fitting G : Set G)
  let D (n : ℕ) := (derivedSeries C n).map C.subtype
  have hzero : ∃ n, D n = ⊥ := by
    obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := C)
    exact ⟨n, by simp [D, hn]⟩
  -- A derived term lying in the Fitting subgroup is central in the preceding term.
  have hstep (n : ℕ) (hn : D (n + 1) ≤ fitting G) : D n ≤ fitting G := by
    have hcomm : ⁅D n, D n⁆ = D (n + 1) := by
      simp only [D, derivedSeries_succ, Subgroup.map_commutator]
    have hnil : Group.IsNilpotent (D n) := by
      apply isNilpotent_of_lowerCentralSeries_eq_bot (n := 2)
      change ⁅⁅D n, D n⁆, D n⁆ = ⊥
      rw [hcomm, commutator_comm, commutator_eq_bot_iff_le_centralizer]
      have hDC : D n ≤ C := map_subtype_le _
      exact hDC.trans (centralizer_le hn)
    exact le_fitting inferInstance hnil
  have hback (n : ℕ) (hn : D n ≤ fitting G) : D 0 ≤ fitting G := by
    induction n with
    | zero => exact hn
    | succ n ih => exact ih (hstep n hn)
  obtain ⟨n, hn⟩ := hzero
  have h := hback n (hn ▸ bot_le)
  simpa [D, ← MonoidHom.range_eq_map] using h

private def fittingPrimeTo (G : Type*) [Group G] (p : ℕ) : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ N ≤ fitting G ∧ ¬ p ∣ Nat.card N}

private instance fittingPrimeTo_normal (p : ℕ) : (fittingPrimeTo G p).Normal :=
  Subgroup.sSup_normal _ fun _ h => h.1

private lemma fittingPrimeTo_le_fitting (p : ℕ) : fittingPrimeTo G p ≤ fitting G :=
  sSup_le fun _ h => h.2.1

private lemma not_dvd_card_sup [Finite G] {p : ℕ} [hp : Fact p.Prime]
    {H K : Subgroup G} [K.Normal] (hH : ¬ p ∣ Nat.card H) (hK : ¬ p ∣ Nat.card K) :
    ¬ p ∣ Nat.card (H ⊔ K : Subgroup G) := by
  have hcard : Nat.card (H ⊔ K : Subgroup G) = K.relIndex H * Nat.card K := by
    rw [← Subgroup.relIndex_sup_right H K]
    calc
      Nat.card (H ⊔ K : Subgroup G) = _ := ((K.subgroupOf (H ⊔ K)).index_mul_card).symm
      _ = _ := congrArg (K.relIndex (H ⊔ K) * ·)
        (Nat.card_congr (subgroupOfEquivOfLe (le_sup_right : K ≤ H ⊔ K)).toEquiv)
  rw [hcard]
  intro hd
  rcases hp.out.dvd_mul.mp hd with h | h
  · exact hH (h.trans (K.relIndex_dvd_card H))
  · exact hK h

private lemma fittingPrimeTo_not_dvd [Finite G] {p : ℕ} [hp : Fact p.Prime] :
    ¬ p ∣ Nat.card (fittingPrimeTo G p) := by
  classical
  let S : Set (Subgroup G) := {N | N.Normal ∧ N ≤ fitting G ∧ ¬ p ∣ Nat.card N}
  let s := (Set.toFinite S).toFinset
  have hS : fittingPrimeTo G p = s.sup id := by
    rw [Finset.sup_id_eq_sSup]
    change sSup S = sSup (↑s : Set (Subgroup G))
    simp [s]
  rw [hS]
  have hs : ∀ H ∈ s, H.Normal ∧ ¬ p ∣ Nat.card H := fun H hH => by
    have h : H ∈ S := (Set.Finite.mem_toFinset _).mp hH
    exact ⟨h.1, h.2.2⟩
  revert hs
  induction s using Finset.induction_on with
  | empty => intro _; simpa using hp.out.not_dvd_one
  | insert H t ht ih =>
    intro hs
    have hH := hs H (Finset.mem_insert_self H t)
    have := hH.1
    rw [Finset.sup_insert, id_eq, sup_comm]
    exact not_dvd_card_sup (ih fun K hK => hs K (Finset.mem_insert_of_mem hK)) hH.2

private lemma pGroup_card_coprime [Finite G] {p : ℕ} [hp : Fact p.Prime]
    {P A : Subgroup G} (hP : IsPGroup p P) (hA : ¬ p ∣ Nat.card A) :
    (Nat.card P).Coprime (Nat.card A) := by
  obtain ⟨k, hk⟩ := hP.exists_card_eq
  rw [hk]
  exact (hp.out.coprime_pow_of_not_dvd hA).symm

private lemma not_dvd_card_of_prime_ne [Finite G] {p q : ℕ} [hp : Fact p.Prime]
    [hq : Fact q.Prime] (h : p ≠ q) (hG : IsPGroup q G) : ¬ p ∣ Nat.card G := by
  obtain ⟨n, hn⟩ := hG.exists_card_eq
  rw [hn]
  exact fun hdiv => h ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp (hp.out.dvd_of_dvd_pow hdiv))

private lemma fitting_eq_pCore_sup [Finite G] [Group.IsNilpotent (fitting G)]
    {p : ℕ} [Fact p.Prime] : fitting G = pCore G p ⊔ fittingPrimeTo G p := by
  refine le_antisymm ?_ (sup_le pCore_le_fitting (fittingPrimeTo_le_fitting p))
  apply le_of_sylows
  intro q _ Q
  have := Q.characteristic_of_normal (inferInstance : Q.Normal)
  let R := (Q : Subgroup (fitting G)).map (fitting G).subtype
  have hR : R.Normal := inferInstance
  have hRq : IsPGroup q R := Q.isPGroup'.map _
  by_cases hpq : p = q
  · subst q
    exact (le_pCore hR hRq).trans le_sup_left
  · have hRA : R ≤ fittingPrimeTo G p :=
      le_sSup ⟨hR, map_subtype_le _, not_dvd_card_of_prime_ne hpq hRq⟩
    exact hRA.trans le_sup_right

private lemma commute_of_normal_of_pGroup [Finite G] {p : ℕ} [Fact p.Prime]
    {P A : Subgroup G} [P.Normal] [A.Normal] (hP : IsPGroup p P) (hA : ¬ p ∣ Nat.card A)
    {x y : G} (hx : x ∈ P) (hy : y ∈ A) : Commute x y :=
  commute_of_normal_of_disjoint P A inferInstance inferInstance
    (disjoint_of_coprime_natCard (pGroup_card_coprime hP hA)) x y hx hy

private lemma commute_of_pGroup_le_nilpotent [Finite G] {p : ℕ} [Fact p.Prime]
    {H P A : Subgroup G} [Group.IsNilpotent H] [A.Normal] (hPH : P ≤ H) (hAH : A ≤ H)
    (hP : IsPGroup p P) (hA : ¬ p ∣ Nat.card A) {x y : G} (hx : x ∈ P) (hy : y ∈ A) :
    Commute x y := by
  obtain ⟨S, hS⟩ := (hP.comap_subtype (K := H)).exists_le_sylow
  have hcard : Nat.card (A.subgroupOf H) = Nat.card A :=
    Nat.card_congr (subgroupOfEquivOfLe hAH).toEquiv
  exact (commute_of_normal_of_pGroup S.isPGroup' (hcard ▸ hA)
    (x := (⟨x, hPH hx⟩ : H)) (y := (⟨y, hAH hy⟩ : H)) (hS hx) hy).map H.subtype

private lemma le_map_of_normal_sylow {p : ℕ} [Fact p.Prime] {J P : Subgroup G}
    (S : Sylow p J) [S.Normal] (hPJ : P ≤ J) (hP : IsPGroup p P) :
    P ≤ (S : Subgroup J).map J.subtype := by
  have h := S.is_maximal' ((hP.comap_subtype (K := J)).to_sup_of_normal_right S.isPGroup')
    le_sup_right
  have hPS : P.subgroupOf J ≤ (S : Subgroup J) := h ▸ le_sup_left
  exact fun x hx => ⟨⟨x, hPJ hx⟩, hPS hx, rfl⟩

private lemma pow_eq_one_of_mem_card {A : Subgroup G} {x : G} (hx : x ∈ A) :
    x ^ Nat.card A = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (A.orderOf_dvd_natCard hx)

private lemma eq_one_of_conj_eq_mul {x z b : G} {n : ℕ}
    (h : b * x * b⁻¹ = x * z) (hc : Commute x z) (hx : x ^ n = 1)
    (hz : n.Coprime (orderOf z)) : z = 1 := by
  have hpow : (x * z) ^ n = 1 := by rw [← h, conj_pow, hx, mul_one, mul_inv_cancel]
  rw [hc.mul_pow, hx, one_mul] at hpow
  exact orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes hz (orderOf_dvd_of_pow_eq_one hpow) (dvd_refl _))

/-- A commutator fixed by the first element is trivial when their orders are coprime. -/
private lemma commute_of_commutator_coprime {x y : G} (hc : Commute x ⁅x, y⁆)
    (hcop : (orderOf x).Coprime (orderOf ⁅x, y⁆)) : Commute x y := by
  have h : y * x * y⁻¹ = x * ⁅x, y⁆⁻¹ := by
    rw [hc.inv_right.eq, commutatorElement_def]
    group
  apply commutatorElement_eq_one_iff_commute.mp
  exact inv_eq_one.mp (eq_one_of_conj_eq_mul h hc.inv_right (pow_orderOf_eq_one x)
    (by simpa only [orderOf_inv] using hcop))

private lemma nilpotent_sup_of_le_centralizer {A B : Subgroup G}
    [Group.IsNilpotent A] [Group.IsNilpotent B] (h : B ≤ centralizer (A : Set G)) :
    Group.IsNilpotent (A ⊔ B : Subgroup G) := by
  have hc (a : A) (b : B) : Commute (A.subtype a) (B.subtype b) :=
    mem_centralizer_iff.mp (h b.2) a a.2
  let f := A.subtype.noncommCoprod B.subtype hc
  have hr : f.range = A ⊔ B := by
    simpa only [Subgroup.subtype_range] using MonoidHom.noncommCoprod_range A.subtype B.subtype hc
  have hnil := Group.nilpotent_of_surjective f.rangeRestrict f.rangeRestrict_surjective
  exact hr ▸ hnil

private lemma commute_of_le_fitting_centralizers [Finite G] [Group.IsSolvable G]
    [Group.IsNilpotent (fitting G)] {p : ℕ} [Fact p.Prime] {Q R : Subgroup G}
    (hQp : IsPGroup p Q) (hRp : ¬ p ∣ Nat.card R) (hBQ : pCore G p ≤ Q)
    (hQA : Q ≤ centralizer (fittingPrimeTo G p : Set G))
    (hRB : R ≤ centralizer (pCore G p : Set G)) {x y : G} (hx : x ∈ Q) (hy : y ∈ R) :
    Commute y x := by
  let B := pCore G p
  let A := fittingPrimeTo G p
  let d := ⁅y, x⁆
  have hdA : d ∈ centralizer (A : Set G) :=
    commutator_le_right (⊤ : Subgroup G) _ (commutator_mem_commutator (mem_top y) (hQA hx))
  have hdB : d ∈ centralizer (B : Set G) :=
    commutator_le_left _ (⊤ : Subgroup G) (commutator_mem_commutator (hRB hy) (mem_top x))
  have hF : fitting G = B ⊔ A := fitting_eq_pCore_sup
  -- The commutator centralizes both factors of the Fitting subgroup.
  have hdF : d ∈ fitting G := by
    apply centralizer_fitting_le
    apply mem_centralizer_iff.mpr
    intro u hu
    change u ∈ fitting G at hu
    rw [hF] at hu
    obtain ⟨b, hb, a, ha, rfl⟩ := mem_sup_of_normal_right.mp hu
    exact (show Commute b d from mem_centralizer_iff.mp hdB b hb).mul_left
      (mem_centralizer_iff.mp hdA a ha)
  rw [hF] at hdF
  obtain ⟨b, hb, a, ha, hd⟩ := mem_sup_of_normal_right.mp hdF
  have hax : Commute a x := mem_centralizer_iff.mp (hQA hx) a ha
  have hba : Commute b a := mem_centralizer_iff.mp (hQA (hBQ hb)) a ha |>.symm
  have hc : Commute (b * x) a := hba.mul_left hax.symm
  have hconj : y * x * y⁻¹ = (b * x) * a := calc
    _ = d * x := by dsimp [d]; rw [commutatorElement_def]; group
    _ = (b * a) * x := by rw [hd]
    _ = _ := by rw [mul_assoc, hax.eq, ← mul_assoc]
  -- Both conjugates of `x` and elements of `Q` have order dividing `Nat.card Q`.
  have hpow : (b * x * a) ^ Nat.card Q = 1 := by
    rw [← hconj, conj_pow, pow_eq_one_of_mem_card hx, mul_one, mul_inv_cancel]
  rw [hc.mul_pow, pow_eq_one_of_mem_card (Q.mul_mem (hBQ hb) hx), one_mul] at hpow
  have ha1 : a = 1 := orderOf_eq_one_iff.mp <|
    Nat.eq_one_of_dvd_coprimes (pGroup_card_coprime hQp fittingPrimeTo_not_dvd)
      (orderOf_dvd_of_pow_eq_one hpow) (A.orderOf_dvd_natCard ha)
  have hdB' : d ∈ B := by rwa [← hd, ha1, mul_one]
  exact commute_of_commutator_coprime (mem_centralizer_iff.mp (hRB hy) d hdB').symm
    (((pGroup_card_coprime (P := B) pCore_isPGroup hRp).symm.coprime_dvd_left
      (R.orderOf_dvd_natCard hy)).coprime_dvd_right (B.orderOf_dvd_natCard hdB'))

-- Geoff Robinson's Sylow characterization of Fischer subgroups (MathOverflow 454060).
private lemma exists_sylow_centralizer [Finite G] [Group.IsSolvable G]
    {J : Subgroup G} (hJ : IsFischer J) {p : ℕ} [Fact p.Prime] (P : Sylow p J) :
    let C := centralizer (fittingPrimeTo G p : Set G)
    ∃ S : Sylow p C, (S : Subgroup C).map C.subtype = (P : Subgroup J).map J.subtype := by
  obtain ⟨hJnil, hFJ, hmax⟩ := hJ
  have : Group.IsNilpotent (fitting G) := nilpotent_of_le hFJ
  let A := fittingPrimeTo G p
  let B := pCore G p
  let C := centralizer (A : Set G)
  let P' := (P : Subgroup J).map J.subtype
  have hPp : IsPGroup p P' := P.isPGroup'.map _
  have hPJ : P' ≤ J := map_subtype_le _
  have hAJ : A ≤ J := (fittingPrimeTo_le_fitting p).trans hFJ
  have hBJ : B ≤ J := pCore_le_fitting.trans hFJ
  have hPC : P' ≤ C := fun x hx => mem_centralizer_iff.mpr fun a ha =>
    (commute_of_pGroup_le_nilpotent hPJ hAJ hPp fittingPrimeTo_not_dvd hx ha).symm
  have hBP : B ≤ P' := le_map_of_normal_sylow P hBJ pCore_isPGroup
  obtain ⟨S, hS⟩ := (hPp.comap_subtype (K := C)).exists_le_sylow
  let Q := (S : Subgroup C).map C.subtype
  have hQp : IsPGroup p Q := S.isPGroup'.map _
  have hQC : Q ≤ C := map_subtype_le _
  have hPQ : P' ≤ Q := fun x hx => ⟨⟨x, hPC hx⟩, hS hx, rfl⟩
  let T := J ⊓ centralizer (Q : Set G)
  have hJQT : J ≤ Q ⊔ T := by
    apply le_of_sylows
    intro q _ R
    by_cases hpq : p = q
    · subst q
      have := Sylow.unique_of_normal P (inferInstance : P.Normal)
      rw [Subsingleton.elim R P]
      exact hPQ.trans le_sup_left
    · refine le_trans ?_ le_sup_right
      intro y hy
      let R' := (R : Subgroup J).map J.subtype
      have hRJ : R' ≤ J := map_subtype_le _
      have hRq : IsPGroup q R' := R.isPGroup'.map _
      have hRB : R' ≤ centralizer (B : Set G) := fun r hr => mem_centralizer_iff.mpr fun b hb =>
        (commute_of_pGroup_le_nilpotent hRJ hBJ hRq
          (not_dvd_card_of_prime_ne (Ne.symm hpq) pCore_isPGroup) hr hb).symm
      exact ⟨hRJ hy, mem_centralizer_iff.mpr fun x hx =>
        (commute_of_le_fitting_centralizers hQp (not_dvd_card_of_prime_ne hpq hRq)
          (hBP.trans hPQ) hQC hRB hx hy).symm⟩
  have : Group.IsNilpotent Q := hQp.isNilpotent
  have : Group.IsNilpotent T := nilpotent_of_le inf_le_left
  have hQT := hmax (Q ⊔ T) (nilpotent_sup_of_le_centralizer inf_le_right) hJQT
  have hQJ : Q ≤ J := hQT ▸ le_sup_left
  have hQP : Q ≤ P' := le_map_of_normal_sylow P hQJ hQp
  exact ⟨S, le_antisymm hQP hPQ⟩

private lemma exists_sylow_subgroupOf_normal [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (N : Subgroup G) [N.Normal] :
    ∃ Q : Sylow p N, (Q : Subgroup N) = (P : Subgroup G).subgroupOf N := by
  let Q : Sylow p N := default
  obtain ⟨P₀, hP₀⟩ := Q.exists_comap_subtype_eq
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P₀ P
  refine ⟨(MulAut.conjNormal g : MulAut N) • Q, ?_⟩
  rw [← hg, Sylow.pointwise_smul_def, Sylow.coe_subgroup_smul, ← hP₀,
    Subgroup.pointwise_smul_def, Subgroup.pointwise_smul_def]
  ext x
  change (∃ y : N, (y : G) ∈ P₀ ∧ MulAut.conjNormal g y = x) ↔
    ∃ y : G, y ∈ P₀ ∧ g * y * g⁻¹ = (x : G)
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, (MulAut.conjNormal_apply g y).symm⟩
  · rintro ⟨y, hy, he⟩
    have hyN : y ∈ N := by
      have h := (inferInstance : N.Normal).conj_mem' (x : G) x.2 g
      rw [← he] at h
      simpa [mul_assoc] using h
    exact ⟨⟨y, hyN⟩, hy, Subtype.ext ((MulAut.conjNormal_apply g ⟨y, hyN⟩).trans he)⟩

-- The embedding argument for nilpotence is also used in
-- GromovPolynomialGrowth.GromovPolynomialGrowthTheorem.
private lemma nilpotent_comap_of_injective {H : Type*} [Group H] {A : Subgroup H}
    [Group.IsNilpotent A] (f : G →* H) (hf : Function.Injective f) :
    Group.IsNilpotent (A.comap f) :=
  Group.nilpotent_of_mulEquiv (MonoidHom.ofInjective (f := f.subgroupComap A)
    (fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)))).symm

private lemma isFischer_subgroupOf_normal [Finite G] [Group.IsSolvable G]
    {J : Subgroup G} (hJ : IsFischer J) (M : Subgroup G) [M.Normal] :
    IsFischer (J.subgroupOf M) := by
  have hJnil := hJ.1
  have hFJ := hJ.2.1
  refine ⟨nilpotent_comap_of_injective M.subtype M.subtype_injective,
    (fitting_le_subgroupOf_normal M).trans (subgroupOf_mono M hFJ), ?_⟩
  intro K hK hJK
  apply le_antisymm ?_ hJK
  let D := K.map M.subtype
  have hDM : D ≤ M := map_subtype_le _
  have hJM : J ⊓ M ≤ D := by
    rw [← subgroupOf_map_subtype]
    exact Subgroup.map_mono hJK
  have : Group.IsNilpotent D := nilpotent_map M.subtype
  have hDJ : D ≤ J := by
    apply le_of_sylows
    intro p _ U
    let Q := (U : Subgroup D).map D.subtype
    let A := fittingPrimeTo G p
    let C := centralizer (A : Set G)
    have hQp : IsPGroup p Q := U.isPGroup'.map _
    have hQD : Q ≤ D := map_subtype_le _
    have hAD : A ⊓ M ≤ D :=
      (inf_le_inf_right M ((fittingPrimeTo_le_fitting p).trans hFJ)).trans hJM
    have hAp : ¬ p ∣ Nat.card (A ⊓ M : Subgroup G) := fun hp =>
      fittingPrimeTo_not_dvd (hp.trans (card_dvd_of_le (inf_le_left : A ⊓ M ≤ A)))
    -- Conjugation by Q fixes A ∩ M, and its commutators with A lie in A ∩ M.
    have hQC : Q ≤ C := by
      intro x hx
      apply mem_centralizer_iff.mpr
      intro a ha
      have hcA : ⁅x, a⁆ ∈ A := commutator_le_right (⊤ : Subgroup G) A
        (commutator_mem_commutator (mem_top x) ha)
      have hcM : ⁅x, a⁆ ∈ M := commutator_le_left M (⊤ : Subgroup G)
        (commutator_mem_commutator (hDM (hQD hx)) (mem_top a))
      have hc : ⁅x, a⁆ ∈ A ⊓ M := ⟨hcA, hcM⟩
      have hcop := (pGroup_card_coprime hQp hAp).coprime_dvd_left (Q.orderOf_dvd_natCard hx)
      exact (commute_of_commutator_coprime
        (commute_of_pGroup_le_nilpotent hQD hAD hQp hAp hx hc)
        (hcop.coprime_dvd_right ((A ⊓ M).orderOf_dvd_natCard hc))).symm
    let P : Sylow p J := default
    obtain ⟨S, hS⟩ := exists_sylow_centralizer hJ P
    let N := M.subgroupOf C
    obtain ⟨S₀, hS₀⟩ := exists_sylow_subgroupOf_normal S N
    let R := (S₀ : Subgroup N).map (C.subtype.comp N.subtype)
    have hSJ : (S : Subgroup C).map C.subtype ≤ J := hS ▸ map_subtype_le _
    have hRD : R ≤ D := by
      rintro _ ⟨r, hr, rfl⟩
      change r ∈ (S₀ : Subgroup N) at hr
      rw [hS₀] at hr
      have hrs : (r : C) ∈ S := hr
      exact hJM ⟨hSJ ⟨(r : C), hrs, rfl⟩, r.2⟩
    have hRQ : R ≤ Q := le_map_of_normal_sylow U hRD (S₀.isPGroup'.map _)
    let Q₀ := (Q.subgroupOf C).subgroupOf N
    have hQ₀p : IsPGroup p Q₀ := (hQp.comap_subtype (K := C)).comap_subtype
    have hQeq := S₀.is_maximal' hQ₀p (show (S₀ : Subgroup N) ≤ Q₀ from
      fun x hx => hRQ ⟨x, hx, rfl⟩)
    intro x hx
    let xC : C := ⟨x, hQC hx⟩
    let xN : N := ⟨xC, hDM (hQD hx)⟩
    have hxS₀ : xN ∈ (S₀ : Subgroup N) := hQeq ▸ (show xN ∈ Q₀ from hx)
    rw [hS₀] at hxS₀
    have hxS : xC ∈ S := hxS₀
    exact hSJ ⟨xC, hxS, rfl⟩
  exact map_le_iff_le_comap.mp hDJ

private lemma isFischer_comap_equiv {H : Type*} [Group H] {J : Subgroup H}
    (e : G ≃* H) (hJ : IsFischer J) : IsFischer (J.comap e.toMonoidHom) := by
  obtain ⟨hJnil, hFJ, hmax⟩ := hJ
  refine ⟨nilpotent_comap_of_injective _ e.injective, ?_, ?_⟩
  · apply sSup_le
    rintro N ⟨hN, hNnil⟩
    apply map_le_iff_le_comap.mp
    exact (le_fitting (hN.map _ e.surjective) (nilpotent_map e.toMonoidHom)).trans hFJ
  · intro K hK hJK
    have hJK' : J ≤ K.map e.toMonoidHom := by
      simpa only [map_comap_eq_self_of_surjective (f := e.toMonoidHom) e.surjective] using
        Subgroup.map_mono (f := e.toMonoidHom) hJK
    rw [← comap_map_eq_self_of_injective (f := e.toMonoidHom) e.injective K,
      hmax _ (nilpotent_map e.toMonoidHom) hJK']

end OMA.Mo454060

open OMA.Mo454060

theorem OMA.solution : type_of% @OMA.S_mo_454060.main := by
  intro G _ _ _ J M hJ hM
  rw [Subgroup.inf_subgroupOf_right]
  induction hM with
  | top => exact isFischer_comap_equiv Subgroup.topEquiv hJ
  | step H K hHK _ hN ih =>
    have h := isFischer_subgroupOf_normal ih (H.subgroupOf K)
    exact isFischer_comap_equiv (Subgroup.subgroupOfEquivOfLe hHK).symm h
