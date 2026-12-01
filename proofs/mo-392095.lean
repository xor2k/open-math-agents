import OMAStatements.S_mo_392095

open Filter Set TopologicalSpace
open scoped BigOperators Topology

namespace OMA.Mo392095

open OMA.S_mo_392095

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private abbrev Rows := {j : ℕ → ℕ // StrictMono j}

private def Good (x : ℕ → ℕ → X) (v : ℕ → V) (η : ℝ) (N : ℕ) : Set Rows :=
  {j | ∀ n ≥ N, ∀ (i : Fin (n + 1) → ℕ) (a : Fin (n + 1) → ℝ),
    StrictMono i → n ≤ i 0 → (∀ k, a k ∈ Set.Icc (-1) 1) →
    |‖∑ k, a k • x (j.val k.val) (i k)‖ - ‖∑ k, a k • v (j.val k.val)‖| ≤ η}

/-- A fixed finite row prefix makes the tail error estimate uniform. -/
private theorem uniform_prefix {x : ℕ → ℕ → X} {v : ℕ → V} {η : ℝ} (hη : 0 < η)
    (hgen : ∀ j : Rows, ∃ δ, Generates (fun k => x (j.val k)) (fun k => v (j.val k)) δ) :
    ∃ (N p : ℕ) (b : Rows), ∀ j : Rows, (∀ k < p, j.val k = b.val k) → j ∈ Good x v η N := by
  have hc : IsClosed {j : ℕ → ℕ | StrictMono j} := by
    have heq : {j : ℕ → ℕ | StrictMono j} =
        ⋂ k : ℕ, (fun j : ℕ → ℕ => (j k, j (k + 1))) ⁻¹'
          {z : ℕ × ℕ | z.1 < z.2} := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
      exact ⟨fun h k => h (Nat.lt_succ_self k), strictMono_nat_of_lt_succ⟩
    rw [heq]
    exact isClosed_iInter fun k =>
      (isClosed_discrete _).preimage ((continuous_apply k).prodMk (continuous_apply (k + 1)))
  have : IsCompletelyPseudoMetrizableSpace Rows := hc.isCompletelyPseudoMetrizableSpace
  have : Nonempty Rows := ⟨⟨id, strictMono_id⟩⟩
  have hclosed (N : ℕ) : IsClosed (Good x v η N) := by
    let P (n : ℕ) : Set (Fin (n + 1) → ℕ) :=
      {r | ∀ (i : Fin (n + 1) → ℕ) (a : Fin (n + 1) → ℝ),
        StrictMono i → n ≤ i 0 → (∀ k, a k ∈ Set.Icc (-1) 1) →
        |‖∑ k, a k • x (r k) (i k)‖ - ‖∑ k, a k • v (r k)‖| ≤ η}
    have heq : Good x v η N =
        ⋂ n : ℕ, ⋂ _ : N ≤ n, (fun j : Rows => fun k : Fin (n + 1) => j.val k.val) ⁻¹' P n := by
      ext j
      simp only [Good, P, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [heq]
    refine isClosed_iInter fun n => isClosed_iInter fun _ => (isClosed_discrete _).preimage ?_
    exact continuous_pi fun k => (continuous_apply k.val).comp continuous_subtype_val
  have hcover : ⋃ N, Good x v η N = Set.univ := by
    refine Set.eq_univ_of_forall fun j => ?_
    obtain ⟨δ, _, _, hlim, hest⟩ := hgen j
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 η hη)
    exact Set.mem_iUnion.2 ⟨N, fun n hn i a hi hni ha =>
      (hest n i a hi hni ha).le.trans (hN n hn).le⟩
  obtain ⟨N, b, hb⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  obtain ⟨U, hU, hpre⟩ := isOpen_induced_iff.1 (isOpen_interior :
    IsOpen (interior (Good x v η N)))
  have hbU : b.val ∈ U := by
    change b ∈ Subtype.val ⁻¹' U
    rwa [hpre]
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 hU b.val hbU
  refine ⟨N, I.sup id + 1, b, fun j hj => interior_subset ?_⟩
  rw [← hpre]
  apply hsub
  intro k hk
  rw [hj k (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))]
  exact (hu k hk).2

private def splice (p : ℕ) (f g : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k < p then f k else g (k - p)

private theorem splice_suffix (p : ℕ) (f g : ℕ → ℕ) (k : ℕ) :
    splice p f g (p + k) = g k := by
  rw [splice, if_neg (not_lt_of_ge (Nat.le_add_right p k)), Nat.add_sub_cancel_left]

private theorem strictMono_splice {p : ℕ} {f g : ℕ → ℕ}
    (hf : StrictMonoOn f (Set.Iio p)) (hg : StrictMono g)
    (hfg : ∀ k < p, f k < g 0) : StrictMono (splice p f g) := by
  intro k l hkl
  by_cases hl : l < p
  · have hk : k < p := hkl.trans hl
    simpa [splice, hk, hl] using hf (show k ∈ Set.Iio p from hk) hl hkl
  · by_cases hk : k < p
    · simpa [splice, hk, hl] using (hfg k hk).trans_le (hg.monotone (Nat.zero_le (l - p)))
    · have hsub : k - p < l - p := by omega
      simpa [splice, hk, hl] using hg hsub

private def extendFin {n : ℕ} (f : Fin (n + 1) → ℕ) : ℕ → ℕ :=
  splice (n + 1) (fun k => if h : k < n + 1 then f ⟨k, h⟩ else 0)
    (fun k => f (Fin.last n) + 1 + k)

@[simp] private theorem extendFin_apply {n : ℕ} (f : Fin (n + 1) → ℕ) (k : Fin (n + 1)) :
    extendFin f k.val = f k := by
  simp [extendFin, splice, k.isLt]

private theorem strictMono_extendFin {n : ℕ} {f : Fin (n + 1) → ℕ} (hf : StrictMono f) :
    StrictMono (extendFin f) := by
  apply strictMono_splice
  · intro k hk l hl hkl
    exact (by simpa only [dif_pos (show k < n + 1 from hk), dif_pos (show l < n + 1 from hl)]
      using hf (show (⟨k, hk⟩ : Fin (n + 1)) < ⟨l, hl⟩ from hkl))
  · exact fun _ _ hkl => Nat.add_lt_add_left hkl _
  · intro k hk
    simpa [hk] using (hf.monotone (Fin.le_last (⟨k, hk⟩ : Fin (n + 1)))).trans_lt
      (Nat.lt_succ_self (f (Fin.last n)))

private theorem sum_padded {E : Type} [AddCommMonoid E] [Module ℝ E]
    {n m : ℕ} (e : Fin n ↪ Fin m) (a : Fin n → ℝ) (w : Fin m → E) :
    (∑ k, Function.extend e a 0 k • w k) = ∑ k, a k • w (e k) := by
  classical
  calc
    _ = ∑ k ∈ Finset.univ.map e, Function.extend e a 0 k • w k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have h : ¬ ∃ l, e l = k := by simpa only [Finset.mem_map, Finset.mem_univ, true_and] using hk
      rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, zero_smul]
    _ = _ := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun k _ => by rw [e.injective.extend_apply]

/-- Zero coefficients place any sufficiently late row tuple inside the fixed prefix estimate. -/
private theorem uniform_tuples {x : ℕ → ℕ → X} {v : ℕ → V} (hv : IsOneSpreading v)
    (hgen : ∀ j : Rows, ∃ δ, Generates (fun k => x (j.val k)) (fun k => v (j.val k)) δ)
    {η : ℝ} (hη : 0 < η) (n : ℕ) :
    ∃ R T : ℕ, ∀ (r i : Fin (n + 1) → ℕ) (a : Fin (n + 1) → ℝ),
      StrictMono r → StrictMono i → R ≤ r 0 → T ≤ i 0 →
      (∀ k, a k ∈ Set.Icc (-1) 1) →
      |‖∑ k, a k • x (r k) (i k)‖ - ‖∑ k, a k • v k.val‖| ≤ η := by
  obtain ⟨N, p, b, hb⟩ := uniform_prefix hη hgen
  let m := max N (p + n)
  refine ⟨b.val p, m + p, fun r i a hr hi hR hT ha => ?_⟩
  have hr₀ : b.val p ≤ extendFin r 0 :=
    (extendFin_apply r (0 : Fin (n + 1))).symm ▸ hR
  have hi₀ : m + p ≤ extendFin i 0 :=
    (extendFin_apply i (0 : Fin (n + 1))).symm ▸ hT
  let j : Rows := ⟨splice p b.val (extendFin r), strictMono_splice (b.property.strictMonoOn _)
    (strictMono_extendFin hr) (fun k hk => (b.property hk).trans_le hr₀)⟩
  let c := splice p (fun k => m + k) (extendFin i)
  have hc : StrictMono c := by
    refine strictMono_splice (fun k _ l _ hkl => Nat.add_lt_add_left hkl m)
      (strictMono_extendFin hi) (fun k hk => ?_)
    exact (Nat.add_lt_add_left hk m).trans_le hi₀
  have hc₀ : m ≤ c 0 := by
    by_cases hp : 0 < p
    · simp [c, splice, hp]
    · simpa [c, splice, hp] using (Nat.le_add_right m p).trans hi₀
  have hj : j ∈ Good x v η N := hb j (fun k hk => if_pos hk)
  have hm : p + n ≤ m := le_max_right _ _
  let e : Fin (n + 1) ↪ Fin (m + 1) :=
    ⟨fun k => ⟨p + k.val, by have hk := k.isLt; omega⟩,
      fun k l h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  let a' : Fin (m + 1) → ℝ := Function.extend e a 0
  have ha' (k : Fin (m + 1)) : a' k ∈ Set.Icc (-1) 1 := by
    by_cases h : ∃ l, e l = k
    · obtain ⟨l, rfl⟩ := h
      simpa only [a', e.injective.extend_apply] using ha l
    · change Function.extend e a 0 k ∈ Set.Icc (-1) 1
      rw [Function.extend_apply' _ _ _ h, Pi.zero_apply]
      exact ⟨neg_nonpos.mpr zero_le_one, zero_le_one⟩
  have hest := hj m (le_max_left _ _) (fun k => c k.val) a'
    (fun _ _ h => hc h) hc₀ ha'
  change |‖∑ k, Function.extend e a 0 k • x (j.val k.val) (c k.val)‖ -
    ‖∑ k, Function.extend e a 0 k • v (j.val k.val)‖| ≤ η at hest
  rw [sum_padded, sum_padded] at hest
  have hjapply (k : Fin (n + 1)) : j.val (e k).val = r k := by
    change splice p b.val (extendFin r) (p + k.val) = r k
    rw [splice_suffix, extendFin_apply]
  have hcapply (k : Fin (n + 1)) : c (e k).val = i k := by
    change splice p (fun k => m + k) (extendFin i) (p + k.val) = i k
    rw [splice_suffix, extendFin_apply]
  simpa only [hjapply, hcapply, hv (n + 1) r a hr] using hest

/-- A diagonal with sufficiently large indices generates the spreading model. -/
private theorem spreadingModel_of_subarrays {M : ℝ} {x : ℕ → ℕ → X} {v : ℕ → V}
    (hv : IsOneSpreading v)
    (hsub : ∀ j : ℕ → ℕ, StrictMono j →
      IsBasicArray M (fun k => x (j k)) ∧
        ∃ δ, Generates (fun k => x (j k)) (fun k => v (j k)) δ) :
    IsSpreadingModel X v := by
  classical
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hpos (n : ℕ) : 0 < ε n := by
    dsimp [ε]
    positivity
  choose R T hRT using fun n =>
    uniform_tuples hv (fun j => (hsub j.val j.property).2)
      (show 0 < ε n / 2 by positivity) n
  let b (n : ℕ) := (Finset.range (n + 1)).sup (fun k => max (R k) (T k))
  have hb : Monotone b := by
    intro k l hkl
    exact Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hkl))
  let d (n : ℕ) := n + b n
  have hd : StrictMono d := fun k l hkl => Nat.add_lt_add_of_lt_of_le hkl (hb hkl.le)
  have hdom (n k : ℕ) (hnk : n ≤ k) : max (R n) (T n) ≤ d k :=
    (Finset.le_sup (f := fun t => max (R t) (T t)) (Finset.mem_range.2 (Nat.lt_succ_self n))).trans
      ((Nat.le_add_left (b n) n).trans (hd.monotone hnk))
  refine ⟨M, fun k => x (d k) (d k), ε, (hsub d hd).1.2 d hd, ?_⟩
  refine ⟨?_, hpos, tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  · intro k l hkl
    change 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hkl)
  · intro n i a hi hni ha
    have h := hdom n (i 0) hni
    exact (hRT n (d ∘ i) (d ∘ i) a (hd.comp hi) (hd.comp hi)
      ((le_max_left _ _).trans h) ((le_max_right _ _).trans h) ha).trans_lt (by linarith [hpos n])

end OMA.Mo392095

open OMA.S_mo_392095 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392095.main) := by
  rintro ⟨X, V, gX, gV, sX, sV, _, _, M, C, x, v, ε, _, _, _, _, hv, hsub, hnot⟩
  let := gX
  let := gV
  let := sX
  let := sV
  apply hnot
  exact Mo392095.spreadingModel_of_subarrays hv fun j hj => by
    obtain ⟨hb, δ, _, hg⟩ := hsub j hj
    exact ⟨hb, δ, hg⟩
