import OMAStatements.S_mo_187146
open OMA.S_mo_187146
open Set BigOperators

namespace Mo187146

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def supp (x : ι → ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => x i ≠ 0

@[simp] lemma mem_supp (x : ι → ℝ) (i : ι) : i ∈ supp x ↔ x i ≠ 0 := by
  classical
  simp [supp]

def masks (S : Submodule ℝ (ι → ℝ)) : Set (Finset ι) :=
  {T | ∃ x ∈ S, (∀ i, 0 ≤ x i) ∧ supp x = T}

noncomputable def rays (S : Submodule ℝ (ι → ℝ)) : Finset (Finset ι) :=
  by
    classical
    exact Finset.univ.filter fun T => T ∈ masks S ∧ T.Nonempty ∧
      ∀ U ∈ masks S, U.Nonempty → U ⊆ T → U = T

lemma mem_masks {S : Submodule ℝ (ι → ℝ)} {x : ι → ℝ}
    (hx : x ∈ S) (hn : ∀ i, 0 ≤ x i) : supp x ∈ masks S := ⟨x, hx, hn, rfl⟩

lemma drop_coord {S : Submodule ℝ (ι → ℝ)} {x z : ι → ℝ}
    (hx : x ∈ S) (hz : z ∈ S) (hn : ∀ i, 0 ≤ x i)
    (hs : supp z ⊆ supp x) (hp : ∃ i, 0 < z i) :
    ∃ y ∈ S, (∀ i, 0 ≤ y i) ∧ supp y ⊂ supp x ∧
      ∀ i, z i = 0 → y i = x i := by
  classical
  let A := Finset.univ.filter fun i => 0 < z i
  have ha : A.Nonempty := by
    obtain ⟨i, hi⟩ := hp
    exact ⟨i, by simp [A, hi]⟩
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image A (fun i => x i / z i) ha
  have hjz : 0 < z j := by simpa [A] using hj
  let t := x j / z j
  let y := x - t • z
  have ht : 0 ≤ t := div_nonneg (hn _) hjz.le
  have hy : ∀ i, 0 ≤ y i := by
    intro i
    change 0 ≤ x i - t * z i
    by_cases hi : 0 < z i
    · have h := hjmin i (by simp [A, hi])
      exact sub_nonneg.mpr ((le_div_iff₀ hi).mp h)
    · exact sub_nonneg.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hi)) (hn _))
  have sub : supp y ⊆ supp x := by
    intro i hi
    simp only [mem_supp] at *
    intro h
    have hz0 : z i = 0 := by
      by_contra hnz
      exact (mem_supp x i).mp (hs ((mem_supp z i).mpr hnz)) h
    exact hi (by simp [y, h, hz0])
  refine ⟨y, S.sub_mem hx (S.smul_mem t hz), hy, lt_of_le_of_ne sub ?_, ?_⟩
  · intro h
    have hjx := hs (show j ∈ supp z by simpa using hjz.ne')
    rw [← h, mem_supp] at hjx
    apply hjx
    change x j - (x j / z j) * z j = 0
    rw [div_mul_cancel₀ _ hjz.ne', sub_self]
  · intro i hi
    simp [y, hi]

lemma find_ray {S : Submodule ℝ (ι → ℝ)} {T : Finset ι}
    (hT : T ∈ masks S) {i : ι} (hi : i ∈ T) :
    ∃ U ∈ rays S, i ∈ U ∧ U ⊆ T := by
  classical
  let A : Finset (Finset ι) := Finset.univ.filter
    (fun U => U ∈ masks S ∧ i ∈ U ∧ U ⊆ T)
  have hA : T ∈ A := by simp [A, hT, hi]
  obtain ⟨U, hU, hmin⟩ := Finset.exists_min_image A Finset.card ⟨T, hA⟩
  have hU' : U ∈ masks S ∧ i ∈ U ∧ U ⊆ T := by simpa [A] using hU
  refine ⟨U, ?_, hU'.2.1, hU'.2.2⟩
  simp only [rays, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hU'.1, ⟨i, hU'.2.1⟩, ?_⟩
  intro V hV hv hsub
  by_contra hne
  by_cases hiv : i ∈ V
  · have hh := hmin V (by simp [A, hV, hiv, hsub.trans hU'.2.2])
    exact (not_lt_of_ge hh) (Finset.card_lt_card (lt_of_le_of_ne hsub hne))
  · obtain ⟨x, hx, hn, rfl⟩ := hU'.1
    obtain ⟨z, hz, hzn, rfl⟩ := hV
    obtain ⟨j, hj⟩ := hv
    have hp : 0 < z j := lt_of_le_of_ne (hzn j) ((mem_supp z j).mp hj).symm
    obtain ⟨y, hy, hyn, hys, hyi⟩ := drop_coord hx hz hn hsub ⟨j, hp⟩
    have hi' : i ∈ supp y := by
      rw [mem_supp, hyi i (by simpa using hiv), ← mem_supp]
      exact hU'.2.1
    have hh := hmin (supp y) (by simp [A, mem_masks hy hyn, hi', hys.le.trans hU'.2.2])
    exact (not_lt_of_ge hh) (Finset.card_lt_card hys)

noncomputable def pad (A : Finset ι) : (A → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x i := if h : i ∈ A then x ⟨i,h⟩ else 0
  map_add' x y := by ext i; by_cases h : i ∈ A <;> simp [h]
  map_smul' c x := by ext i; by_cases h : i ∈ A <;> simp [h]

lemma ray_card {S : Submodule ℝ (ι → ℝ)} {U : Finset ι} (hU : U ∈ rays S) :
    U.card ≤ Module.finrank ℝ ((ι → ℝ) ⧸ S) + 1 := by
  classical
  simp only [rays, Finset.mem_filter, Finset.mem_univ, true_and] at hU
  obtain ⟨i, hi⟩ := hU.2.1
  let A := U.erase i
  let L := S.mkQ.comp (pad A)
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro w hw
    have hz : pad A w ∈ S := by
      exact (Submodule.Quotient.mk_eq_zero S).mp hw
    by_contra hw0
    have hw0' : w ≠ 0 := hw0
    obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra! h
      exact hw0' (funext h)
    obtain ⟨x, hx, hn, hxu⟩ := hU.1
    let z := if 0 < w j then pad A w else -(pad A w)
    have hz' : z ∈ S := by
      dsimp [z]
      split_ifs
      · exact hz
      · exact S.neg_mem hz
    have hz0 (k : ι) (hk : k ∉ A) : z k = 0 := by
      dsimp [z]
      split_ifs <;> simp [pad, hk]
    have hzs : supp z ⊆ supp x := by
      rw [hxu]
      intro k hk
      by_contra hku
      exact (mem_supp z k).mp hk (hz0 k (fun h => hku (Finset.mem_of_mem_erase h)))
    have hpos : 0 < z j := by
      dsimp [z]
      split_ifs with h
      · simpa [pad, j.property] using h
      · have : w j < 0 := lt_of_le_of_ne (le_of_not_gt h) hj
        simpa [pad, j.property] using this
    obtain ⟨y, hy, hyn, hlt, hzero⟩ := drop_coord hx hz' hn hzs ⟨j,hpos⟩
    have hyi : i ∈ supp y := by
      rw [mem_supp, hzero i (hz0 i (Finset.notMem_erase i U)), ← mem_supp, hxu]
      exact hi
    rw [hxu] at hlt
    exact hlt.ne (hU.2.2 _ (mem_masks hy hyn) ⟨i,hyi⟩ hlt.le)
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
  change (U.erase i).card ≤ _ at h
  have hh := Finset.card_erase_add_one hi
  omega

lemma basis_core (S : Submodule ℝ (ι → ℝ)) (h1 : (1 : ι → ℝ) ∈ S) :
    ∃ K : Finset ι, K.card ≤ Module.finrank ℝ ((ι → ℝ) ⧸ S) *
      (Module.finrank ℝ ((ι → ℝ) ⧸ S) + 1) ∧
      ∀ i, ∃ x ∈ S, (∀ j, 0 ≤ x j) ∧ i ∈ supp x ∧ supp x ⊆ insert i K := by
  classical
  let q := S.mkQ
  let e := Pi.basisFun ℝ ι
  have hspan : Submodule.span ℝ (Set.range fun i => q (e i)) = ⊤ := by
    change Submodule.span ℝ (Set.range ((q : _ → _) ∘ (e : _ → _))) = ⊤
    rw [Set.range_comp, Submodule.span_image, e.span_eq, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr S.mkQ_surjective
  obtain ⟨B, hBsub, hBspan, hBind⟩ :=
    exists_linearIndependent ℝ (Set.range fun i => q (e i))
  haveI : Fintype B := ((Set.finite_range _).subset hBsub).fintype
  have hBcard := hBind.fintype_card_le_finrank
  have hchoose (u : B) : ∃ i, q (e i) = u.val := hBsub u.property
  choose v hv using hchoose
  have hex (u : B) : ∃ U ∈ rays S, v u ∈ U := by
    have hm := mem_masks h1 (fun _ => zero_le_one)
    have hi : v u ∈ supp (1 : ι → ℝ) := by simp
    obtain ⟨U, hU, hiU, _⟩ := find_ray hm hi
    exact ⟨U, hU, hiU⟩
  choose R hR hRv using hex
  let K := Finset.univ.biUnion R
  have hKcard : K.card ≤ Module.finrank ℝ ((ι → ℝ) ⧸ S) *
      (Module.finrank ℝ ((ι → ℝ) ⧸ S) + 1) := calc
    K.card ≤ ∑ u, (R u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u : B, (Module.finrank ℝ ((ι → ℝ) ⧸ S) + 1) :=
      Finset.sum_le_sum fun u _ => ray_card (hR u)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      exact Nat.mul_le_mul_right _ hBcard
  refine ⟨K, hKcard, ?_⟩
  have hx (u : B) : ∃ x ∈ S, (∀ j, 0 ≤ x j) ∧ supp x = R u := by
    have hh := hR u
    simp only [rays, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    exact hh.1
  choose x hxS hxn hxs using hx
  let z := ∑ u, x u
  have hz : z ∈ S := S.sum_mem fun u _ => hxS u
  have hzval (j : ι) : z j = ∑ u, x u j := by simp [z, Finset.sum_apply]
  have hzn (j : ι) : 0 ≤ z j := by
    rw [hzval]
    exact Finset.sum_nonneg fun u _ => hxn u j
  have hzpos (j : ι) (hj : j ∈ K) : 0 < z j := by
    obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hj
    rw [← hxs, mem_supp] at hu
    rw [hzval]
    exact lt_of_lt_of_le (lt_of_le_of_ne (hxn u j) hu.symm)
      (Finset.single_le_sum (fun w _ => hxn w j) (Finset.mem_univ u))
  have hz0 (j : ι) (hj : j ∉ K) : z j = 0 := by
    rw [hzval]
    apply Finset.sum_eq_zero
    intro u hu
    by_contra hn
    exact hj (Finset.mem_biUnion.mpr ⟨u, hu, by simpa [← hxs] using hn⟩)
  intro i
  by_cases hi : i ∈ K
  · exact ⟨z, hz, hzn, (mem_supp z i).mpr (hzpos i hi).ne', fun j hj =>
      Finset.mem_insert_of_mem (by by_contra h; exact (mem_supp z j).mp hj (hz0 j h))⟩
  let L := q.comp (pad K)
  have hL : L.range = ⊤ := by
    apply top_unique
    rw [← hspan, ← hBspan]
    apply Submodule.span_le.mpr
    intro u hu
    let j := v ⟨u,hu⟩
    have hj : j ∈ K := Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hRv ⟨u,hu⟩⟩
    refine ⟨Pi.single (⟨j,hj⟩ : K) 1, ?_⟩
    have he : pad K (Pi.single (⟨j,hj⟩ : K) 1) = e j := by
      ext k
      by_cases h : k = j
      · subst k
        simp [pad, hj, e, Pi.basisFun_apply]
      · by_cases hk : k ∈ K <;> simp [pad, hk, e, Pi.basisFun_apply, Pi.single_apply, h,
          Subtype.ext_iff]
    change q (pad K (Pi.single (⟨j,hj⟩ : K) 1)) = u
    rw [he]
    exact hv ⟨u,hu⟩
  obtain ⟨w, hw⟩ := LinearMap.range_eq_top.mp hL (q (e i))
  let p := pad K w
  have hp0 (j : ι) (hj : j ∉ K) : p j = 0 := by simp [p, pad, hj]
  have hmem : e i - p ∈ S :=
    (Submodule.Quotient.eq S).mp hw.symm
  let t := ∑ j ∈ K, |p j| / z j
  have ht (j : ι) (hj : j ∈ K) : p j ≤ t * z j := by
    apply le_trans (le_abs_self (p j))
    apply (div_le_iff₀ (hzpos j hj)).mp
    exact Finset.single_le_sum (fun k hk => div_nonneg (abs_nonneg _) (hzn k)) hj
  let y := e i - p + t • z
  have hyout (j : ι) (hj : j ∉ K) : y j = e i j := by
    simp [y, hp0 j hj, hz0 j hj]
  refine ⟨y, S.add_mem hmem (S.smul_mem t hz), ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ K
    · change 0 ≤ e i j - p j + t * z j
      have hn : 0 ≤ e i j := by
        simp only [e, Pi.basisFun_apply, Pi.single_apply]
        split_ifs <;> norm_num
      linarith [ht j hj]
    · rw [hyout j hj]
      simp only [e, Pi.basisFun_apply, Pi.single_apply]
      split_ifs <;> norm_num
  · simp [hyout i hi, e, Pi.basisFun_apply]
  · intro j hj
    by_contra hn
    have h : j ≠ i ∧ j ∉ K := by simpa using hn
    exact (mem_supp y j).mp hj (by simp [hyout j h.2, e, Pi.basisFun_apply, Pi.single_apply, h.1])

noncomputable def active (S : Submodule ℝ (ι → ℝ)) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => (Pi.single i (1 : ℝ) : ι → ℝ) ∉ S

lemma card_active (S : Submodule ℝ (ι → ℝ)) (h1 : (1 : ι → ℝ) ∈ S)
    (hsep : ∀ i j : ι, i ≠ j → ∃ T ∈ masks S, i ∈ T ∧ j ∉ T)
    (a b : ℕ) (ha : Module.finrank ℝ ((ι → ℝ) ⧸ S) ≤ a)
    (hb : (rays S).card ≤ Fintype.card ι + b) :
    (active S).card ≤ a * (a + 1) + (b + a * (a + 1)) * (a + 1) := by
  classical
  obtain ⟨K, hK, hKx⟩ := basis_core S h1
  have hk : K.card ≤ a * (a + 1) := hK.trans (Nat.mul_le_mul ha (by omega))
  let D := Finset.univ \ K
  have hR (i : D) : ∃ T ∈ rays S, i.val ∈ T ∧ T ⊆ insert i.val K := by
    obtain ⟨x, hx, hn, hi, hsub⟩ := hKx i
    obtain ⟨T, hT, hit, hts⟩ := find_ray (mem_masks hx hn) hi
    exact ⟨T, hT, hit, hts.trans hsub⟩
  choose R hR hRi hRsub using hR
  have hRinj : Function.Injective R := by
    intro i j he
    apply Subtype.ext
    have hij := hRsub j (he ▸ hRi i)
    exact (Finset.mem_insert.mp hij).resolve_right
      (Finset.mem_sdiff.mp i.property).2
  let B := Finset.univ.image R
  have hB : B ⊆ rays S := by
    intro U hU
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU
    exact hR i
  have hBc : B.card = Fintype.card ι - K.card := by
    rw [Finset.card_image_of_injective _ hRinj, Finset.card_univ, Fintype.card_coe]
    simp [D, Finset.card_sdiff]
  have hkc : K.card ≤ Fintype.card ι := by
    simpa using Finset.card_le_card (Finset.subset_univ K)
  let E := rays S \ B
  have hec : E.card ≤ b + K.card := by
    rw [Finset.card_sdiff_of_subset hB]
    omega
  have hcover : active S ⊆ K ∪ E.biUnion id := by
    intro i hi
    by_cases hik : i ∈ K
    · exact Finset.mem_union_left _ hik
    let ii : D := ⟨i, by simp [D, hik]⟩
    have ht : ∃ j ∈ R ii, j ≠ i := by
      by_contra! h
      obtain ⟨x, hx, hn, hxs⟩ := (show R ii ∈ masks S from by
        have hh := hR ii
        simp only [rays, Finset.mem_filter, Finset.mem_univ, true_and] at hh
        exact hh.1)
      have hxi : x i ≠ 0 := (mem_supp x i).mp (hxs ▸ (hRi ii))
      have heq : x = x i • (Pi.single i 1 : ι → ℝ) := by
        ext j
        by_cases hj : j = i
        · subst j; simp
        · have hz : x j = 0 := by
            by_contra hz
            exact hj (h j (hxs ▸ (mem_supp x j).mpr hz))
          simp [hz, Pi.single_apply, hj]
      have hx' : x i • (Pi.single i 1 : ι → ℝ) ∈ S := heq ▸ hx
      have hsing := S.smul_mem (x i)⁻¹ hx'
      rw [smul_smul, inv_mul_cancel₀ hxi, one_smul] at hsing
      exact (by simpa [active] using hi : (Pi.single i 1 : ι → ℝ) ∉ S) hsing
    obtain ⟨j, hj, hji⟩ := ht
    obtain ⟨T, hT, hit, hjt⟩ := hsep i j hji.symm
    obtain ⟨U, hU, hiU, hUT⟩ := find_ray hT hit
    have hUB : U ∉ B := by
      intro hu
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
      have hki : i = k.val := (Finset.mem_insert.mp (hRsub k hiU)).resolve_right hik
      have heq : ii = k := Subtype.ext hki
      exact hjt (hUT (heq ▸ hj))
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨U, Finset.mem_sdiff.mpr ⟨hU,hUB⟩, hiU⟩)
  calc
    (active S).card ≤ (K ∪ E.biUnion id).card := Finset.card_le_card hcover
    _ ≤ K.card + (E.biUnion id).card := Finset.card_union_le _ _
    _ ≤ K.card + ∑ U ∈ E, U.card := Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ K.card + ∑ _U ∈ E, (a + 1) := Nat.add_le_add_left
      (Finset.sum_le_sum fun U hU => (ray_card (Finset.mem_sdiff.mp hU).1).trans (by omega)) _
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact Nat.add_le_add hk (Nat.mul_le_mul_right _ (hec.trans (Nat.add_le_add_left hk _)))


noncomputable def evaluation {d : ℕ} (v : ι → Ambient d) :
    (ℝ × (Ambient d →ₗ[ℝ] ℝ)) →ₗ[ℝ] (ι → ℝ) where
  toFun p i := p.1 + p.2 (v i)
  map_add' p q := by
    ext i
    change (p.1 + q.1) + (p.2 (v i) + q.2 (v i)) = (p.1 + p.2 (v i)) + (q.1 + q.2 (v i))
    ring
  map_smul' c p := by ext i; change c * p.1 + c * p.2 (v i) = _; simp [mul_add]

lemma eval_rank {d : ℕ} (v : ι → Ambient d)
    (h : (interior (convexHull ℝ (range v))).Nonempty) :
    Module.finrank ℝ (evaluation v).range = d + 1 := by
  have ha := affineSpan_eq_top_of_nonempty_interior h
  have hinj : Function.Injective (evaluation v) := by
    intro p q hpq
    let f := AffineMap.mk' (fun x => p.1 + p.2 x) p.2 0 (by intro x; simp [add_comm])
    let g := AffineMap.mk' (fun x => q.1 + q.2 x) q.2 0 (by intro x; simp [add_comm])
    have he : f = g := AffineMap.ext_on ha (by
      rintro x ⟨i,rfl⟩
      exact congrFun hpq i)
    exact Prod.ext (by simpa [f, g, AffineMap.mk'] using congrArg (fun f : Ambient d →ᵃ[ℝ] ℝ => f 0) he)
      (congrArg AffineMap.linear he)
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_self]
  have hdual := Module.finrank_eq_card_basis (Module.finBasis ℝ (Ambient d)).dualBasis
  change Module.finrank ℝ (Ambient d →ₗ[ℝ] ℝ) = _ at hdual
  rw [hdual, Fintype.card_fin, finrank_euclideanSpace, Fintype.card_fin]
  omega

def faceFrom {d : ℕ} (v : ι → Ambient d) (T : Finset ι) : Set (Ambient d) :=
  convexHull ℝ (v '' {i | i ∉ T})

lemma eval_expose {d : ℕ} (v : ι → Ambient d) (p : ℝ × (Ambient d →ₗ[ℝ] ℝ))
    (h : ∀ i, 0 ≤ evaluation v p i) :
    (∀ y ∈ convexHull ℝ (range v), 0 ≤ p.1 + p.2 y) ∧
    faceFrom v (supp (evaluation v p)) =
      convexHull ℝ (range v) ∩ {y | p.1 + p.2 y = 0} := by
  classical
  have hn : ∀ y ∈ convexHull ℝ (range v), 0 ≤ p.1 + p.2 y := by
    intro y hy
    have hh := convexHull_min (s := range v) (t := {x | -p.1 ≤ p.2 x})
      (by rintro _ ⟨i,rfl⟩; have := h i; change 0 ≤ p.1 + p.2 (v i) at this; change -p.1 ≤ p.2 (v i); linarith)
      (convex_halfSpace_ge p.2.isLinear (-p.1)) hy
    change -p.1 ≤ p.2 y at hh
    linarith
  refine ⟨hn, ?_⟩
  apply Set.Subset.antisymm
  · apply convexHull_min
    · rintro _ ⟨i,hi,rfl⟩
      exact ⟨subset_convexHull ℝ _ ⟨i,rfl⟩, by
        simpa [evaluation] using (not_not.mp (mt (mem_supp _ _).mpr hi))⟩
    · exact (convex_convexHull ℝ _).inter (by
        intro x hx y hy a b ha hb hab
        change p.1 + p.2 x = 0 at hx
        change p.1 + p.2 y = 0 at hy
        change p.1 + p.2 (a • x + b • y) = 0
        simp only [map_add, map_smul, smul_eq_mul]
        have hx' : p.2 x = -p.1 := by linarith
        have hy' : p.2 y = -p.1 := by linarith
        rw [hx', hy', ← add_mul, hab, one_mul, add_neg_cancel])
  · rintro y ⟨hy, hy0⟩
    change p.1 + p.2 y = 0 at hy0
    obtain ⟨κ, inst, w, z, hw, hsum, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hy
    choose j hj using hz
    have hzero : ∑ k, w k * (p.1 + p.2 (z k)) = 0 := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
      convert hy0 using 1
      rw [map_sum]
      simp
    have hz0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (hw k) (hn _ (subset_convexHull ℝ _ ⟨j k,hj k⟩)))).mp hzero
    let A := Finset.univ.filter fun k => w k ≠ 0
    have hA (k : κ) (hk : k ∈ A) : z k ∈ v '' {i | i ∉ supp (evaluation v p)} := by
      refine ⟨j k, ?_, hj k⟩
      have hh := (mul_eq_zero.mp (hz0 k (Finset.mem_univ _))).resolve_left
        (Finset.mem_filter.mp hk).2
      simp [evaluation, hj k, hh]
    have hsum' : ∑ k ∈ A, w k = 1 := by
      rw [← hsum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      split_ifs with hk <;> simp_all
    have heq : ∑ k ∈ A, w k • z k = ∑ k, w k • z k := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      split_ifs with hk <;> simp_all
    rw [← heq]
    exact (convex_convexHull ℝ _).sum_mem (fun k _ => hw k) hsum'
      (fun k hk => subset_convexHull ℝ _ (hA k hk))

noncomputable def face_equiv {d : ℕ} (v : ι → Ambient d) (hv : Function.Injective v) :
    (OrderDual {T // T ∈ masks (evaluation v).range}) ≃o
      FacePoset (convexHull ℝ (range v)) := by
  classical
  let fn : (OrderDual {T // T ∈ masks (evaluation v).range}) →
      FacePoset (convexHull ℝ (range v)) := fun T =>
    ⟨faceFrom v T.val, by
      obtain ⟨x, ⟨p,rfl⟩, hn, hT⟩ := T.property
      rw [← hT, (eval_expose v p hn).2]
      exact Or.inr ⟨-p.2, p.1, fun y hy => by
        have := (eval_expose v p hn).1 y hy
        change -(p.2 y) ≤ p.1
        linarith, by ext y; simp; intro _; constructor <;> intro h <;> linarith⟩⟩
  have hmem (T : OrderDual {T // T ∈ masks (evaluation v).range}) (i : ι) :
      v i ∈ (fn T).val ↔ i ∉ T.val := by
    obtain ⟨x, ⟨p,rfl⟩, hn, hT⟩ := T.property
    change v i ∈ faceFrom v T.val ↔ _
    rw [← hT, (eval_expose v p hn).2]
    have hi := subset_convexHull ℝ (range v) (mem_range_self i)
    simp [hi, evaluation]
  have hord (T U : OrderDual {T // T ∈ masks (evaluation v).range}) :
      fn T ≤ fn U ↔ T ≤ U := by
    constructor
    · intro h i hi
      by_contra ht
      exact (hmem U i).mp (h ((hmem T i).mpr ht)) hi
    · intro h
      apply convexHull_mono
      rintro _ ⟨i,hi,rfl⟩
      exact ⟨i, fun hui => hi (h hui), rfl⟩
  refine ⟨Equiv.ofBijective fn ⟨?_, ?_⟩, ?_⟩
  · intro T U he
    exact le_antisymm ((hord _ _).mp he.le) ((hord _ _).mp he.ge)
  · intro F
    rcases F.property with h | ⟨l,c,hc,h⟩
    · have h1 : (1 : ι → ℝ) ∈ (evaluation v).range := ⟨(1,0), by ext i; simp [evaluation]⟩
      refine ⟨⟨supp (1 : ι → ℝ), mem_masks h1 (fun _ => zero_le_one)⟩, Subtype.ext ?_⟩
      change faceFrom v (supp (1 : ι → ℝ)) = F.val
      rw [h]
      simp [faceFrom]
    · let p : ℝ × (Ambient d →ₗ[ℝ] ℝ) := (c,-l)
      have hn (i : ι) : 0 ≤ evaluation v p i := by
        have hh := hc _ (subset_convexHull ℝ (range v) (mem_range_self i))
        change 0 ≤ c + -(l (v i))
        linarith
      refine ⟨⟨supp (evaluation v p), mem_masks ⟨p,rfl⟩ hn⟩, Subtype.ext ?_⟩
      change faceFrom v (supp (evaluation v p)) = F.val
      rw [(eval_expose v p hn).2,h]
      ext y
      simp [p]
      intro _
      constructor <;> intro h <;> linarith
  · exact hord _ _


lemma eval_sep {d : ℕ} (v : ι → Ambient d) (hv : Function.Injective v)
    (he : ∀ i, v i ∈ extremePoints ℝ (convexHull ℝ (range v))) :
    ∀ i j : ι, i ≠ j → ∃ T ∈ masks (evaluation v).range, i ∈ T ∧ j ∉ T := by
  classical
  intro i j hij
  let A := v '' {k | k ≠ j}
  let P := convexHull ℝ (range v)
  have hsub : convexHull ℝ A ⊆ P := convexHull_mono (by rintro _ ⟨k,_,rfl⟩; exact ⟨k,rfl⟩)
  have hnot : v j ∉ convexHull ℝ A := by
    intro h
    have hh : v j ∈ extremePoints ℝ (convexHull ℝ A) := by
      exact ⟨h, fun x hx y hy hz => (he j).2 (hsub hx) (hsub hy) hz⟩
    obtain ⟨k,hk,hkj⟩ := extremePoints_convexHull_subset hh
    exact hk (hv hkj)
  have hc : IsCompact (convexHull ℝ A) := ((Set.toFinite _).image v).isCompact_convexHull ℝ
  obtain ⟨f,r,s,hrs,hlt,hgt⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ A) hc (convex_singleton (𝕜 := ℝ) (v j)) isClosed_singleton
    (Set.disjoint_singleton_left.mpr hnot).symm
  let p : ℝ × (Ambient d →ₗ[ℝ] ℝ) := (f (v j), -f.toLinearMap)
  have hp (k : ι) : evaluation v p k = f (v j) - f (v k) := by simp [evaluation,p,sub_eq_add_neg]
  have hpos (k : ι) (hk : k ≠ j) : 0 < evaluation v p k := by
    rw [hp]
    have h₁ := hrs (v k) (subset_convexHull ℝ A ⟨k,hk,rfl⟩)
    have h₂ := hgt (v j) (Set.mem_singleton _)
    linarith
  have hj : evaluation v p j = 0 := by rw [hp,sub_self]
  refine ⟨supp (evaluation v p), mem_masks ⟨p,rfl⟩ ?_, (mem_supp _ _).mpr (hpos i hij).ne',
    fun h => (mem_supp _ _).mp h hj⟩
  intro k
  by_cases hk : k = j
  · simp [hk,hj]
  · exact (hpos k hk).le

lemma rays_bound {d : ℕ} (v : ι → Ambient d) (hv : Function.Injective v)
    (hsep : ∀ i j : ι, i ≠ j → ∃ T ∈ masks (evaluation v).range, i ∈ T ∧ j ∉ T)
    (hn : 1 < Fintype.card ι) (N : ℕ)
    (hN : (facets (convexHull ℝ (range v))).encard ≤ (N : ENat)) :
    (rays (evaluation v).range).card ≤ N := by
  classical
  let S := (evaluation v).range
  let P := convexHull ℝ (range v)
  let e := face_equiv v hv
  have hmem {T : Finset ι} (hT : T ∈ masks S) (i : ι) :
      v i ∈ (e ⟨T,hT⟩).val ↔ i ∉ T := by
    obtain ⟨x, ⟨p,rfl⟩, hn', rfl⟩ := hT
    change v i ∈ faceFrom v _ ↔ _
    rw [(eval_expose v p hn').2]
    have hi := subset_convexHull ℝ (range v) (mem_range_self i)
    simp [hi,evaluation]
  have hf (T : (rays S : Finset (Finset ι))) :
      T.val ∈ masks S ∧ T.val.Nonempty ∧
        ∀ U ∈ masks S, U.Nonempty → U ⊆ T.val → U = T.val := by
    simpa only [rays, Finset.mem_filter, Finset.mem_univ, true_and] using T.property
  have hf' (T : (rays S : Finset (Finset ι))) : (e ⟨T.val,(hf T).1⟩).val ∈ facets P := by
    let F := e ⟨T.val,(hf T).1⟩
    obtain ⟨i,hi⟩ := (hf T).2.1
    haveI : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hn
    obtain ⟨j,hji⟩ := exists_ne i
    have ht : ∃ k, k ∉ T.val := by
      by_contra! h
      obtain ⟨U,hU,hiU,hjU⟩ := hsep i j hji.symm
      exact hjU (((hf T).2.2 U hU ⟨i,hiU⟩ (fun k _ => h k)) ▸ h j)
    obtain ⟨k,hk⟩ := ht
    refine ⟨⟨v k,(hmem (hf T).1 k).mpr hk⟩, F.property, ?_, ?_⟩
    · intro heq
      exact (hmem (hf T).1 i).mp (heq ▸ subset_convexHull ℝ (range v) (mem_range_self i)) hi
    · intro G hG hFG
      obtain ⟨U,hU⟩ := e.surjective (⟨G,hG⟩ : FacePoset P)
      have hel : e ⟨T.val,(hf T).1⟩ ≤ e U := by
        rw [hU]
        exact hFG.1
      have hsub : U.val ⊆ T.val := e.le_iff_le.mp hel
      have hun : ¬ U.val.Nonempty := by
        intro h
        have hEq := (hf T).2.2 U.val U.property h hsub
        apply hFG.ne
        have he : (⟨T.val,(hf T).1⟩ : OrderDual {T // T ∈ masks S}) = U := Subtype.ext hEq.symm
        exact congrArg Subtype.val ((congrArg e he).trans hU)
      have hEmp : U.val = ∅ := Finset.not_nonempty_iff_eq_empty.mp hun
      have huG : (e U).val = G := congrArg Subtype.val hU
      rw [← huG]
      change faceFrom v U.val = _
      rw [hEmp]
      simp [faceFrom,P,Set.image_univ]
  let fn : ↥(rays S) → ↥(facets P) :=
    fun T => ⟨(e ⟨T.val,(hf T).1⟩).val, hf' T⟩
  have hi : Function.Injective fn := by
    intro T U h
    apply Subtype.ext
    have hh : e ⟨T.val,(hf T).1⟩ = e ⟨U.val,(hf U).1⟩ :=
      Subtype.ext (congrArg (fun F : ↥(facets P) => F.val) h)
    exact congrArg (fun t : OrderDual {T // T ∈ masks S} => t.val) (e.injective hh)
  obtain ⟨hfin,hcard⟩ := Set.encard_le_coe_iff_finite_ncard_le.mp hN
  letI := hfin.fintype
  have hh := Fintype.card_le_of_injective fn hi
  rw [Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hh
  exact hh.trans hcard


noncomputable def actPart {κ : Type} (S : Submodule ℝ (ι → ℝ))
    (l : (active S : Finset ι) ↪ κ) (T : Finset ι) : Finset κ := by
  classical
  exact (Finset.univ.filter fun i : (active S : Finset ι) => i.val ∈ T).map l

noncomputable def freePart {k : ℕ} (S : Submodule ℝ (ι → ℝ))
    (e : {i // i ∉ active S} ≃ Fin k) (T : Finset ι) : Finset (Fin k) := by
  classical
  exact (Finset.univ.filter fun i : {i // i ∉ active S} => i.val ∈ T).map e.toEmbedding

lemma act_mem {κ : Type} (S : Submodule ℝ (ι → ℝ))
    (l : (active S : Finset ι) ↪ κ) (T : Finset ι) (i : active S) :
    l i ∈ actPart S l T ↔ i.val ∈ T := by
  classical
  simp [actPart]

lemma free_mem {k : ℕ} (S : Submodule ℝ (ι → ℝ))
    (e : {i // i ∉ active S} ≃ Fin k) (T : Finset ι) (i : {i // i ∉ active S}) :
    e i ∈ freePart S e T ↔ i.val ∈ T := by
  classical
  simp [freePart]

lemma edit_mask {k : ℕ} (S : Submodule ℝ (ι → ℝ)) (e : {i // i ∉ active S} ≃ Fin k)
    {T : Finset ι} (hT : T ∈ masks S) (B : Finset (Fin k)) :
    ∃ U ∈ masks S, (∀ i ∈ active S, i ∈ U ↔ i ∈ T) ∧ freePart S e U = B := by
  classical
  obtain ⟨x,hx,hn,rfl⟩ := hT
  let y (i : ι) : ℝ := if h : i ∈ active S then x i else if e ⟨i,h⟩ ∈ B then 1 else 0
  have hc : y - x ∈ S := by
    have hh : y - x = ∑ i, Pi.single i (y i - x i) := by
      ext i
      rw [Finset.sum_apply, Finset.sum_pi_single]
      simp
    rw [hh]
    apply S.sum_mem
    intro i _
    by_cases h : i ∈ active S
    · simp [y,h]
    · have he : (Pi.single i (1 : ℝ) : ι → ℝ) ∈ S := by simpa [active] using h
      simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using S.smul_mem (y i - x i) he
  have hy : y ∈ S := by simpa using S.add_mem hc hx
  have hyn (i : ι) : 0 ≤ y i := by
    dsimp [y]
    split_ifs <;> first | exact hn i | norm_num
  refine ⟨supp y, mem_masks hy hyn, fun i h => by simp [y,h], ?_⟩
  ext j
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [free_mem, mem_supp]
  simp [y,i.property]

noncomputable def mask_product {κ : Type} {k : ℕ} (S : Submodule ℝ (ι → ℝ))
    (l : (active S : Finset ι) ↪ κ) (e : {i // i ∉ active S} ≃ Fin k) :
    {T // T ∈ masks S} ≃o
      ({A : Finset κ // ∃ T ∈ masks S, actPart S l T = A} × Finset (Fin k)) := by
  classical
  let fn : {T // T ∈ masks S} →
      ({A : Finset κ // ∃ T ∈ masks S, actPart S l T = A} × Finset (Fin k)) := fun T =>
    (⟨actPart S l T.val, T.val,T.property,rfl⟩, freePart S e T.val)
  have hle (T U : {T // T ∈ masks S}) : fn T ≤ fn U ↔ T ≤ U := by
    constructor
    · intro h i hi
      by_cases ha : i ∈ active S
      · exact (act_mem S l U.val ⟨i,ha⟩).mp
          (h.1 ((act_mem S l T.val ⟨i,ha⟩).mpr hi))
      · exact (free_mem S e U.val ⟨i,ha⟩).mp
          (h.2 ((free_mem S e T.val ⟨i,ha⟩).mpr hi))
    · intro h
      constructor
      · apply Finset.map_subset_map.mpr
        intro i hi
        simpa using h (show i.val ∈ T.val by simpa using hi)
      · apply Finset.map_subset_map.mpr
        intro i hi
        simpa using h (show i.val ∈ T.val by simpa using hi)
  refine ⟨Equiv.ofBijective fn ⟨?_,?_⟩, hle _ _⟩
  · intro T U h
    exact le_antisymm ((hle _ _).mp h.le) ((hle _ _).mp h.ge)
  · rintro ⟨⟨A,T,hT,hA⟩,B⟩
    obtain ⟨U,hU,hact,hfree⟩ := edit_mask S e hT B
    refine ⟨⟨U,hU⟩, Prod.ext (Subtype.ext ?_) hfree⟩
    change actPart S l U = A
    rw [← hA]
    unfold actPart
    congr 1
    ext i
    simpa using hact i i.property

def bound (a b : ℕ) := a * (a + 1) + (b + a * (a + 1)) * (a + 1)

abbrev Code (a b : ℕ) :=
  Fin (a + 1) × Fin (bound a b + 1) × Set (Finset (Fin (bound a b)))

abbrev Model {a b : ℕ} (d : ℕ) (c : Code a b) :=
  OrderDual ({A : Finset (Fin (bound a b)) // A ∈ c.2.2} × Finset (Fin (d + 1 + c.1.val - c.2.1.val)))

lemma model_exists {d a b : ℕ} (hd : 0 < d) {P : Set (Ambient d)} (hP : Qualifies a b P) :
    ∃ c : Code a b, Nonempty (FacePoset P ≃o Model d c) := by
  classical
  obtain ⟨⟨W,hW⟩,hint,hv,hf⟩ := hP
  obtain ⟨hV,hcard⟩ := Set.encard_le_coe_iff_finite_ncard_le.mp hv
  let V := extremePoints ℝ P
  letI : Fintype V := hV.fintype
  let v : V → Ambient d := Subtype.val
  have hvRange : range v = V := by ext x; simp [v,V]
  have hHull : convexHull ℝ (range v) = P := by
    rw [hvRange]
    have hc : IsCompact P := hW ▸ W.finite_toSet.isCompact_convexHull ℝ
    have hconv : Convex ℝ P := hW ▸ convex_convexHull ℝ _
    have hh := closure_convexHull_extremePoints hc hconv
    rwa [(hV.isCompact_convexHull ℝ).isClosed.closure_eq] at hh
  have he (i : V) : v i ∈ extremePoints ℝ (convexHull ℝ (range v)) := hHull.symm ▸ i.property
  have hv' : Function.Injective v := Subtype.val_injective
  let S := (evaluation v).range
  have hr : Module.finrank ℝ S = d + 1 := eval_rank v (hHull.symm ▸ hint)
  have hq := S.finrank_quotient_add_finrank
  rw [hr, Module.finrank_fintype_fun_eq_card] at hq
  have hn : d + 1 ≤ Fintype.card V := by omega
  have hn' : Fintype.card V ≤ d + 1 + a := by
    rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hsep := eval_sep v hv' he
  have hRay := rays_bound v hv' hsep (show 1 < Fintype.card V by omega)
    (d + 1 + b) (hHull.symm ▸ hf)
  change (rays S).card ≤ d + 1 + b at hRay
  have h1 : (1 : V → ℝ) ∈ S := ⟨(1,0), by ext i; simp [evaluation]⟩
  have hA : (active S).card ≤ bound a b :=
    card_active S h1 hsep a b (by omega) (by omega)
  let l : (active S : Finset V) ↪ Fin (bound a b) :=
    ⟨Fin.castLE (show Fintype.card (active S : Finset V) ≤ bound a b by simpa using hA) ∘
      Fintype.equivFin _, (Fin.castLE_injective _).comp (Fintype.equivFin _).injective⟩
  let c : Code a b :=
    (⟨Fintype.card V - (d + 1), by omega⟩,
      ⟨(active S).card, by omega⟩, {A | ∃ T ∈ masks S, actPart S l T = A})
  let e : {i // i ∉ active S} ≃ Fin (d + 1 + c.1.val - c.2.1.val) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl (fun i : V => i ∈ active S), Fintype.card_fin]
      change _ - Fintype.card (active S : Finset V) = _
      rw [Fintype.card_coe]
      dsimp [c]
      omega)
  refine ⟨c, ?_⟩
  rw [← hHull]
  exact ⟨(face_equiv v hv').symm.trans (mask_product S l e).dual⟩

end Mo187146

open Mo187146

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_187146.main := by
  classical
  intro a b
  letI : Fintype (Code a b) := Fintype.ofFinite _
  refine ⟨Fintype.card (Code a b), ?_⟩
  intro d hd
  let Q := {P : Set (Ambient d) // Qualifies a b P}
  let code (P : Q) : Code a b := (model_exists hd P.property).choose
  have hc (P : Q) : Nonempty (FacePoset P.val ≃o Model d (code P)) :=
    (model_exists hd P.property).choose_spec
  let R := Set.range code
  letI : Fintype R := Fintype.ofFinite _
  let e := (Fintype.equivFin R).symm
  have hrep (i : Fin (Fintype.card R)) : ∃ P : Q, code P = (e i).val := (e i).property
  choose p hp using hrep
  refine ⟨Fintype.card R, fun i => (p i).val, Fintype.card_le_of_injective Subtype.val
    Subtype.val_injective, fun i => (p i).property, ?_⟩
  intro P hP
  let q : Q := ⟨P,hP⟩
  let i := e.symm ⟨code q,⟨q,rfl⟩⟩
  have hi : code (p i) = code q := (hp i).trans (congrArg Subtype.val (e.apply_symm_apply _))
  obtain ⟨f⟩ := hc q
  obtain ⟨g⟩ := hc (p i)
  have g' : FacePoset (p i).val ≃o Model d (code q) := hi ▸ g
  exact ⟨i,⟨f.trans g'.symm⟩⟩
