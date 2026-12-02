import OMAStatements.S_mo_169123

namespace MO169123Proof

open Finset OMA.S_mo_169123

private def layer {d n q : ℕ} (f : Fin d × Fin n → Fin q) (a : Fin d × Fin n) :
    Fin d × Fin q := (a.1, f a)

private def inputs (d : ℕ) {n : ℕ} (S : Finset (Fin n)) : Finset (Fin d × Fin n) :=
  univ ×ˢ S

private lemma card_inputs (d : ℕ) {n : ℕ} (S : Finset (Fin n)) :
    (inputs d S).card = d * S.card := by
  rw [inputs, card_product, card_univ, Fintype.card_fin]

private noncomputable def bad {d n q : ℕ} (S : Finset (Fin n)) (r : ℕ) :
    Finset (Fin d × Fin n → Fin q) :=
  open Classical in
  univ.filter (fun f => r ≤ (inputs d S).card - ((inputs d S).image (layer f)).card)

private lemma mem_bad {d n q r : ℕ} {S : Finset (Fin n)} {f : Fin d × Fin n → Fin q} :
    f ∈ bad S r ↔ r ≤ (inputs d S).card - ((inputs d S).image (layer f)).card := by
  classical
  simp only [bad, mem_filter, mem_univ, true_and]

/-- A bad assignment can be encoded by (r) repeated inputs, one representative
for each of them in the same layer, and the labels at the remaining inputs. -/
private lemma card_bad {d n q r : ℕ} (S : Finset (Fin n)) (hq : 0 < q) :
    (bad (d := d) (q := q) S r).card ≤
      (d * S.card).choose r * (S.card ^ r * q ^ (d * n - r)) := by
  classical
  let A := inputs d S
  let C := Σ T : ↥(A.powersetCard r), (↥T.val → ↥S) × (↥(univ \ T.val) → Fin q)
  let decode (c : C) (a : Fin d × Fin n) : Fin q :=
    if h : a ∈ c.1.val then
      let b := (a.1, (c.2.1 ⟨a, h⟩).val)
      if hb : b ∈ univ \ c.1.val then c.2.2 ⟨b, hb⟩ else ⟨0, hq⟩
    else c.2.2 ⟨a, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩
  have hcover : bad (d := d) (q := q) S r ⊆ (univ : Finset C).image decode := by
    intro f hf
    let B := A.image (layer f)
    have hex (b : ↥B) : ∃ a ∈ A, layer f a = b.val := mem_image.mp b.property
    choose p hpA hp using hex
    let R := B.attach.image p
    have hRA : R ⊆ A := by
      intro a ha
      obtain ⟨b, _, rfl⟩ := mem_image.mp ha
      exact hpA b
    have hRcard : R.card ≤ B.card :=
      (card_image_le (s := B.attach) (f := p)).trans_eq card_attach
    have hr : r ≤ (A \ R).card := by
      have hh := mem_bad.mp hf
      change r ≤ A.card - B.card at hh
      rw [card_sdiff_of_subset hRA]
      omega
    obtain ⟨T, hTR, hTcard⟩ := exists_subset_card_eq hr
    have hTA : T ⊆ A := fun _ ha => (mem_sdiff.mp (hTR ha)).1
    let src (a : ↥T) : ↥B := ⟨layer f a.val, mem_image_of_mem _ (hTA a.property)⟩
    let refs (a : ↥T) : ↥S := ⟨(p (src a)).2, (mem_product.mp (hpA (src a))).2⟩
    have href (a : ↥T) : (a.val.1, (refs a).val) = p (src a) :=
      Prod.ext (congrArg Prod.fst (hp (src a))).symm rfl
    have hout (a : ↥T) : (a.val.1, (refs a).val) ∈ univ \ T := by
      rw [href]
      apply mem_sdiff.mpr
      refine ⟨mem_univ _, fun h => ?_⟩
      exact (mem_sdiff.mp (hTR h)).2 (mem_image_of_mem p (mem_attach _ _))
    let c : C := ⟨⟨T, mem_powersetCard.mpr ⟨hTA, hTcard⟩⟩, refs, fun a => f a.val⟩
    refine mem_image.mpr ⟨c, mem_univ _, funext fun a => ?_⟩
    change (if h : a ∈ T then
      (if hb : (a.1, (refs ⟨a, h⟩).val) ∈ univ \ T then
        f (a.1, (refs ⟨a, h⟩).val) else ⟨0, hq⟩) else f a) = f a
    split_ifs with ha hb
    · rw [href ⟨a, ha⟩]
      exact congrArg Prod.snd (hp (src ⟨a, ha⟩))
    · exact (hb (hout ⟨a, ha⟩)).elim
    · rfl
  calc
    _ ≤ ((univ : Finset C).image decode).card := card_le_card hcover
    _ ≤ Fintype.card C := card_image_le.trans_eq card_univ
    _ = _ := by
      have hterm (T : ↥(A.powersetCard r)) :
          Fintype.card ((↥T.val → ↥S) × (↥(univ \ T.val) → Fin q)) =
            S.card ^ r * q ^ (d * n - r) := by
        have hTcard := (mem_powersetCard.mp T.property).2
        simp [Fintype.card_prod, Fintype.card_coe, hTcard]
      rw [Fintype.card_sigma]
      simp_rw [hterm]
      simp [A, card_inputs]

private def graph {d n q : ℕ} (f : Fin d × Fin n → Fin q) : Finset (Fin n × Fin (d * q)) :=
  univ.image (fun a => (a.2, finProdFinEquiv (layer f a)))

private lemma nbhd_graph {d n q : ℕ} (f : Fin d × Fin n → Fin q) (S : Finset (Fin n)) :
    nbhd (graph f) S = ((inputs d S).image (layer f)).map finProdFinEquiv.toEmbedding := by
  ext v
  simp only [nbhd, graph, mem_image, mem_filter, mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨e, ⟨⟨a, _, rfl⟩, ha⟩, rfl⟩
    exact ⟨layer f a, ⟨a, mem_product.mpr ⟨mem_univ _, ha⟩, rfl⟩, rfl⟩
  · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨_, ⟨⟨a, mem_univ _, rfl⟩, (mem_product.mp ha).2⟩, rfl⟩

private lemma isLeftRegular_graph {d n q : ℕ} (f : Fin d × Fin n → Fin q) :
    IsLeftRegular (graph f) d := by
  intro j
  rw [nbhd_graph, card_map, card_image_of_injOn, card_inputs, card_singleton, mul_one]
  intro a ha b hb hab
  exact Prod.ext (congrArg (Prod.fst : Fin d × Fin q → Fin d) hab)
    ((mem_singleton.mp (mem_product.mp ha).2).trans (mem_singleton.mp (mem_product.mp hb).2).symm)

private lemma mem_nbhd_iff {n m : ℕ} {E : Finset (Fin n × Fin m)} {S : Finset (Fin n)}
    {v : Fin m} : v ∈ nbhd E S ↔ ∃ j ∈ S, (j, v) ∈ E := by
  simp only [nbhd, mem_image, mem_filter, Prod.exists]
  constructor
  · rintro ⟨j, _, ⟨hj, hS⟩, rfl⟩
    exact ⟨j, hS, hj⟩
  · rintro ⟨j, hS, hj⟩
    exact ⟨j, v, ⟨hj, hS⟩, rfl⟩

private lemma nbhd_pair {n m : ℕ} (E : Finset (Fin n × Fin m)) (i j : Fin n) :
    nbhd E {i, j} = nbhd E {i} ∪ nbhd E {j} := by
  ext v
  simp [mem_nbhd_iff, or_and_right, exists_or]

/-- At these parameters, degree two would force four neighbors for each pair,
and degree one forces the four left vertices to have distinct neighbors. -/
private lemma no_small_graph {d m : ℕ} {E : Finset (Fin 4 × Fin m)}
    (hm : m < 4) (hreg : IsLeftRegular E d) (hexp : IsExpander E d 2 (1 / 8)) : False := by
  have hpair (i j : Fin 4) (hij : i ≠ j) :
      (7 / 8 : ℝ) * (d : ℝ) * 2 < ((nbhd E {i, j}).card : ℝ) := by
    have hc : ({i, j} : Finset (Fin 4)).card = 2 := by simp [hij]
    have h := hexp {i, j} (by simp) hc.le
    rw [hc] at h
    norm_num at h ⊢
    exact h
  have hdpos : 0 < d := by
    by_contra! h
    have hz : d = 0 := by omega
    have hs := hexp {(0 : Fin 4)} (by simp) (by simp)
    simp [hreg (0 : Fin 4), hz] at hs
  have hd : d = 1 := by
    have hb : (nbhd E {(0 : Fin 4), 1}).card ≤ m := by
      simpa using card_le_univ (nbhd E {(0 : Fin 4), 1})
    have hbr : ((nbhd E {(0 : Fin 4), 1}).card : ℝ) ≤ 3 := by
      exact_mod_cast (show (nbhd E {(0 : Fin 4), 1}).card ≤ 3 by omega)
    have hlt : (d : ℝ) < 2 := by linarith [hpair 0 1 (by decide)]
    have : d < 2 := by exact_mod_cast hlt
    omega
  have hneigh (i : Fin 4) : ∃ v, nbhd E {i} = {v} :=
    card_eq_one.mp ((hreg i).trans hd)
  choose v hv using hneigh
  have hinj : Function.Injective v := by
    intro i j heq
    by_contra hij
    have h := hpair i j hij
    rw [nbhd_pair, hv i, hv j, heq, union_idempotent, card_singleton, hd] at h
    norm_num at h
  have hcard := Fintype.card_le_of_injective v hinj
  simp at hcard
  omega

private lemma choose_mul_pow_le_exp (N r : ℕ) {x : ℝ} (hx : 0 ≤ x) (hr : r ≤ N) :
    (N.choose r : ℝ) * x ^ r ≤ Real.exp ((N : ℝ) * x) := by
  calc
    _ ≤ (x + 1) ^ N := by
      rw [add_pow]
      have h := single_le_sum
        (f := fun i => x ^ i * (1 : ℝ) ^ (N - i) * (N.choose i : ℝ))
        (fun i _ => by positivity) (mem_range.mpr (by omega : r < N + 1))
      simpa [mul_comm] using h
    _ ≤ Real.exp ((N : ℝ) * x) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) N

/-- Count the assignments that fail for a fixed set of size (s). -/
private lemma card_bad_le {d n q k s : ℕ} {ε : ℝ} (S : Finset (Fin n)) (hcard : S.card = s)
    (hs : 1 ≤ s) (hsk : s ≤ k) (hkn : k ≤ n) (hq₀ : 0 < q) (hε : 0 < ε) (hε₁ : ε < 1)
    (hq : Real.exp 2 * (k : ℝ) ≤ ε * (q : ℝ))
    (hd : 3 + Real.log ((n : ℝ) / (k : ℝ)) ≤ ε * (d : ℝ)) :
    ((bad (d := d) (q := q) S ⌈ε * (d : ℝ) * (s : ℝ)⌉₊).card : ℝ) ≤
      (q : ℝ) ^ (d * n) * Real.exp (-(3 + Real.log ((n : ℝ) / (s : ℝ))) * (s : ℝ)) := by
  have hs₀ : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq₀
  let r := ⌈ε * (d : ℝ) * (s : ℝ)⌉₊
  let x := Real.log ((k : ℝ) / (s : ℝ))
  have hr : ε * (d : ℝ) * (s : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
  have hrds : r ≤ d * s := by
    apply Nat.ceil_le.mpr
    push_cast
    calc
      ε * (d : ℝ) * (s : ℝ) = ε * ((d : ℝ) * (s : ℝ)) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hε₁.le
  have hrN : r ≤ d * n := hrds.trans (Nat.mul_le_mul_left d (hsk.trans hkn))
  have hx : 0 ≤ x := Real.log_nonneg ((one_le_div hs₀).mpr (by exact_mod_cast hsk))
  have hL : 0 ≤ Real.log ((n : ℝ) / (k : ℝ)) :=
    Real.log_nonneg ((one_le_div hk₀).mpr (by exact_mod_cast hkn))
  have hsumlog : Real.log ((n : ℝ) / (s : ℝ)) = Real.log ((n : ℝ) / (k : ℝ)) + x := by
    dsimp [x]
    rw [Real.log_div hn₀.ne' hs₀.ne', Real.log_div hn₀.ne' hk₀.ne',
      Real.log_div hk₀.ne' hs₀.ne']
    ring
  have hratio : (s : ℝ) / (ε * (q : ℝ)) ≤ Real.exp (-(2 + x)) := by
    calc
      _ ≤ (s : ℝ) / (Real.exp 2 * (k : ℝ)) :=
        div_le_div_of_nonneg_left hs₀.le (by positivity) hq
      _ = _ := by
        dsimp [x]
        rw [Real.exp_neg, Real.exp_add, Real.exp_log (by positivity : 0 < (k : ℝ) / (s : ℝ))]
        field_simp
  have htotal : (3 + Real.log ((n : ℝ) / (s : ℝ))) * (s : ℝ) ≤
      (1 + x) * (ε * (d : ℝ) * (s : ℝ)) := by
    have hd₁ : 1 ≤ ε * (d : ℝ) := by linarith
    have h := mul_le_mul_of_nonneg_left hd₁ hx
    rw [hsumlog]
    calc
      _ = (3 + Real.log ((n : ℝ) / (k : ℝ)) + x) * (s : ℝ) := by ring
      _ ≤ (ε * (d : ℝ) + x * (ε * (d : ℝ))) * (s : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hs₀.le
      _ = _ := by ring
  have hqpow : (q : ℝ) ^ (d * n) = (q : ℝ) ^ (d * n - r) * (q : ℝ) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hrN]
  have hchoose : ((d * s).choose r : ℝ) * ε ^ r ≤ Real.exp (ε * (d : ℝ) * (s : ℝ)) := by
    have h := choose_mul_pow_le_exp (d * s) r hε.le hrds
    push_cast at h
    convert h using 2
    ring
  calc
    ((bad (d := d) (q := q) S r).card : ℝ)
        ≤ ((d * s).choose r : ℝ) * ((s : ℝ) ^ r * (q : ℝ) ^ (d * n - r)) := by
      have h := card_bad (d := d) (r := r) S hq₀
      rw [hcard] at h
      exact_mod_cast h
    _ = ((d * s).choose r : ℝ) * ε ^ r * ((s : ℝ) / (ε * (q : ℝ))) ^ r *
          (q : ℝ) ^ (d * n) := by
      rw [hqpow, div_pow, mul_pow]
      field_simp
    _ ≤ Real.exp (ε * (d : ℝ) * (s : ℝ)) * Real.exp ((r : ℝ) * -(2 + x)) *
          (q : ℝ) ^ (d * n) := by
      rw [Real.exp_nat_mul]
      gcongr
    _ = (q : ℝ) ^ (d * n) * Real.exp (ε * (d : ℝ) * (s : ℝ) - (r : ℝ) * (2 + x)) := by
      rw [← Real.exp_add, mul_comm (Real.exp _)]
      congr 2
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hmul := mul_le_mul_of_nonneg_right hr (show 0 ≤ 2 + x by linarith)
      linarith

private lemma choose_decay {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    (n.choose s : ℝ) * Real.exp (-(3 + Real.log ((n : ℝ) / (s : ℝ))) * (s : ℝ)) ≤
      (1 / 2 : ℝ) ^ s := by
  have hs₀ : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let y := (s : ℝ) / (n : ℝ)
  let L := Real.log ((n : ℝ) / (s : ℝ))
  have hny : (n : ℝ) * y = (s : ℝ) := by
    dsimp [y]
    field_simp
  have hchoose := choose_mul_pow_le_exp n s (x := y) (by dsimp [y]; positivity) hsn
  rw [hny] at hchoose
  have hexp : Real.exp (-L) = y := by
    dsimp [L, y]
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hsplit : Real.exp (-(3 + L) * (s : ℝ)) = y ^ s * Real.exp (-3 * (s : ℝ)) := by
    rw [show -(3 + L) * (s : ℝ) = (s : ℝ) * (-L) + (-3 * (s : ℝ)) by ring,
      Real.exp_add, Real.exp_nat_mul, hexp]
  calc
    _ = (n.choose s : ℝ) * y ^ s * Real.exp (-3 * (s : ℝ)) := by rw [hsplit, mul_assoc]
    _ ≤ Real.exp (s : ℝ) * Real.exp (-3 * (s : ℝ)) :=
      mul_le_mul_of_nonneg_right hchoose (Real.exp_nonneg _)
    _ = Real.exp (-2) ^ s := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ (1 / 2 : ℝ) ^ s := by
      apply pow_le_pow_left₀ (Real.exp_nonneg _) _ s
      rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp 2]

private lemma sum_half_lt_one (k : ℕ) : (∑ s ∈ Icc 1 k, (1 / 2 : ℝ) ^ s) < 1 := by
  have hI : Icc 1 k = Ico 1 (k + 1) := by
    ext i
    simp only [mem_Icc, mem_Ico]
    omega
  rw [hI, geom_sum_Ico' (by norm_num) (by omega)]
  have h := pow_pos (by norm_num : 0 < (1 / 2 : ℝ)) (k + 1)
  norm_num at ⊢
  linarith

/-- The union of the failure events is smaller than the space of assignments. -/
private lemma exists_expander {d n q k : ℕ} {ε : ℝ}
    (hkn : k ≤ n) (hq₀ : 0 < q) (hε : 0 < ε) (hε₁ : ε < 1)
    (hq : Real.exp 2 * (k : ℝ) ≤ ε * (q : ℝ))
    (hd : 3 + Real.log ((n : ℝ) / (k : ℝ)) ≤ ε * (d : ℝ)) :
    ∃ f : Fin d × Fin n → Fin q, IsExpander (graph f) d k ε := by
  classical
  let M := (q : ℝ) ^ (d * n)
  let B (s : ℕ) : Finset (Fin d × Fin n → Fin q) :=
    ((univ : Finset (Fin n)).powersetCard s).biUnion
      (fun S => bad S ⌈ε * (d : ℝ) * (s : ℝ)⌉₊)
  let F := (Icc 1 k).biUnion B
  have hB (s : ℕ) (hs : s ∈ Icc 1 k) : ((B s).card : ℝ) ≤ M * (1 / 2 : ℝ) ^ s := by
    obtain ⟨hs₁, hsk⟩ := mem_Icc.mp hs
    let P := (univ : Finset (Fin n)).powersetCard s
    let b (S : Finset (Fin n)) := bad (d := d) (q := q) S ⌈ε * (d : ℝ) * (s : ℝ)⌉₊
    let a := Real.exp (-(3 + Real.log ((n : ℝ) / (s : ℝ))) * (s : ℝ))
    calc
      ((B s).card : ℝ) ≤ ∑ S ∈ P, ((b S).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := P) (t := b))
      _ ≤ ∑ _ ∈ P, M * a := by
        apply sum_le_sum
        intro S hS
        have hcard := (mem_powersetCard.mp hS).2
        exact card_bad_le S hcard hs₁ hsk hkn hq₀ hε hε₁ hq hd
      _ = M * ((n.choose s : ℝ) * a) := by simp [P, mul_left_comm]
      _ ≤ M * (1 / 2 : ℝ) ^ s :=
        mul_le_mul_of_nonneg_left (choose_decay hs₁ (hsk.trans hkn)) (by positivity)
  have hlt : (F.card : ℝ) < M := by
    calc
      _ ≤ ∑ s ∈ Icc 1 k, ((B s).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := Icc 1 k) (t := B))
      _ ≤ ∑ s ∈ Icc 1 k, M * (1 / 2 : ℝ) ^ s := sum_le_sum hB
      _ = M * (∑ s ∈ Icc 1 k, (1 / 2 : ℝ) ^ s) := by rw [mul_sum]
      _ < M := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left (sum_half_lt_one k)
          (show 0 < M by dsimp [M]; positivity)
  obtain ⟨f, hf⟩ : ∃ f, f ∉ F := by
    by_contra! h
    have hu : F = univ := eq_univ_of_forall h
    rw [hu] at hlt
    simp [M] at hlt
  refine ⟨f, ?_⟩
  intro S hS hSk
  have hnot : f ∉ bad S ⌈ε * (d : ℝ) * (S.card : ℝ)⌉₊ := by
    intro h
    apply hf
    exact mem_biUnion.mpr ⟨S.card, mem_Icc.mpr ⟨hS.card_pos, hSk⟩,
      mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, h⟩⟩
  rw [nbhd_graph, card_map]
  by_contra! h
  apply hnot
  apply mem_bad.mpr
  apply Nat.ceil_le.mpr
  rw [Nat.cast_sub card_image_le, card_inputs, Nat.cast_mul]
  linarith only [h]

private lemma exists_bounded_graph (n k : ℕ) (ε : ℝ)
    (hk : 1 ≤ k) (hnk : 2 * k ≤ n) (hε : 0 < ε) (hε₁ : ε < 1) :
    ∃ (d m : ℕ) (E : Finset (Fin n × Fin m)), IsLeftRegular E d ∧ IsExpander E d k ε ∧
      (d : ℝ) ≤ (9 * (Real.exp 2 + 1)) * Real.log ((n : ℝ) / (k : ℝ)) / ε ∧
      (m : ℝ) ≤ (9 * (Real.exp 2 + 1)) * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) / ε ^ 2 := by
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  let L := Real.log ((n : ℝ) / (k : ℝ))
  have hL : (1 / 2 : ℝ) ≤ L := by
    have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (1 / 2 : ℝ))
      rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h
      linarith
    apply hlog.trans (Real.log_le_log (by norm_num) ?_)
    apply (le_div_iff₀ hk₀).mpr
    exact_mod_cast hnk
  have hL₀ : 0 ≤ L := by linarith
  let d := ⌈(3 + L) / ε⌉₊
  let q := ⌈Real.exp 2 * (k : ℝ) / ε⌉₊
  have hd : 3 + L ≤ ε * (d : ℝ) := by
    rw [mul_comm ε]
    exact (div_le_iff₀ hε).mp (Nat.le_ceil _)
  have hq : Real.exp 2 * (k : ℝ) ≤ ε * (q : ℝ) := by
    rw [mul_comm ε]
    exact (div_le_iff₀ hε).mp (Nat.le_ceil _)
  have hq₀ : 0 < q := Nat.one_le_ceil_iff.mpr (by positivity)
  have hd' : (d : ℝ) ≤ 9 * L / ε := by
    calc
      _ ≤ (3 + L) / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ = (3 + L + ε) / ε := by field_simp
      _ ≤ _ := (div_le_div_iff_of_pos_right hε).mpr (by linarith)
  have hq' : (q : ℝ) ≤ (Real.exp 2 + 1) * (k : ℝ) / ε := by
    calc
      _ ≤ Real.exp 2 * (k : ℝ) / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ = (Real.exp 2 * (k : ℝ) + ε) / ε := by field_simp
      _ ≤ _ := (div_le_div_iff_of_pos_right hε).mpr (by linarith)
  obtain ⟨f, hf⟩ := exists_expander (show k ≤ n by omega) hq₀ hε hε₁ hq hd
  refine ⟨d, d * q, graph f, isLeftRegular_graph f, hf, ?_, ?_⟩
  · apply hd'.trans
    have hC : (9 : ℝ) ≤ 9 * (Real.exp 2 + 1) := by linarith [Real.exp_pos 2]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hL₀) hε.le
  · push_cast
    calc
      _ ≤ (9 * L / ε) * ((Real.exp 2 + 1) * (k : ℝ) / ε) :=
        mul_le_mul hd' hq' (Nat.cast_nonneg q) (by positivity)
      _ = _ := by dsimp [L]; ring

end MO169123Proof

open MO169123Proof in
theorem OMA.solution : type_of% @OMA.S_mo_169123.main := by
  constructor
  · exact ⟨9 * (Real.exp 2 + 1), by positivity, exists_bounded_graph⟩
  · rintro ⟨C, _, hC⟩
    obtain ⟨d, m, E, hm, hreg, hexp, _⟩ :=
      hC 4 2 (1 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact no_small_graph hm hreg hexp
