import OMAStatements.S_mo_501423
import Mathlib

open OMA.S_mo_501423

/- A shortest stacking chain does not immediately reverse a step. In affine coordinates
based at its first tetrahedron, the newest vertex after step k has a coordinate with
reduced denominator 3^k, while all the other vertices have denominators dividing 3^(k-1). -/

section Geometry

private lemma inner_eq_half_of_dist_one {u v : P3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : dist u v = 1) :
    @inner ℝ P3 _ u v = 1 / 2 := by
  have h1 : ‖u - v‖ ^ 2 = 1 := by
    rw [← dist_eq_norm, huv, one_pow]
  have h2 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * @inner ℝ P3 _ u v + ‖v‖ ^ 2 :=
    norm_sub_sq_real u v
  rw [hu, hv, one_pow] at h2
  linarith

private lemma linearIndependent_of_unitRegTet {a b c d : P3}
    (hab : dist a b = 1) (hac : dist a c = 1) (had : dist a d = 1)
    (hbc : dist b c = 1) (hbd : dist b d = 1) (hcd : dist c d = 1) :
    LinearIndependent ℝ ![b - a, c - a, d - a] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hu : ‖b - a‖ = 1 := by rw [← dist_eq_norm', hab]
  have hv : ‖c - a‖ = 1 := by rw [← dist_eq_norm', hac]
  have hw : ‖d - a‖ = 1 := by rw [← dist_eq_norm', had]
  have huv : @inner ℝ P3 _ (b - a) (c - a) = 1 / 2 := by
    apply inner_eq_half_of_dist_one hu hv
    simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hbc
  have huw : @inner ℝ P3 _ (b - a) (d - a) = 1 / 2 := by
    apply inner_eq_half_of_dist_one hu hw
    simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hbd
  have hvw : @inner ℝ P3 _ (c - a) (d - a) = 1 / 2 := by
    apply inner_eq_half_of_dist_one hv hw
    simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hcd
  have hvu : @inner ℝ P3 _ (c - a) (b - a) = 1 / 2 := by rw [real_inner_comm]; exact huv
  have hwu : @inner ℝ P3 _ (d - a) (b - a) = 1 / 2 := by rw [real_inner_comm]; exact huw
  have hwv : @inner ℝ P3 _ (d - a) (c - a) = 1 / 2 := by rw [real_inner_comm]; exact hvw
  have hsum : g 0 • (b - a) + g 1 • (c - a) + g 2 • (d - a) = 0 := by
    simpa [Fin.sum_univ_three] using hg
  have h0 : @inner ℝ P3 _ (g 0 • (b - a) + g 1 • (c - a) + g 2 • (d - a)) (b - a) = 0 := by
    rw [hsum, inner_zero_left]
  have h1 : @inner ℝ P3 _ (g 0 • (b - a) + g 1 • (c - a) + g 2 • (d - a)) (c - a) = 0 := by
    rw [hsum, inner_zero_left]
  have h2 : @inner ℝ P3 _ (g 0 • (b - a) + g 1 • (c - a) + g 2 • (d - a)) (d - a) = 0 := by
    rw [hsum, inner_zero_left]
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, hv, hw, one_pow,
    huv, huw, hvw, hvu, hwu, hwv] at h0 h1 h2
  intro i
  fin_cases i <;> dsimp <;> linarith

private noncomputable def basisOfUnitRegTet {a b c d : P3}
    (hab : dist a b = 1) (hac : dist a c = 1) (had : dist a d = 1)
    (hbc : dist b c = 1) (hbd : dist b d = 1) (hcd : dist c d = 1) :
    Module.Basis (Fin 3) ℝ P3 :=
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_of_unitRegTet hab hac had hbc hbd hcd)
    (by simp)

private lemma reflection_unique {a b c d x : P3}
    (hab : dist a b = 1) (hac : dist a c = 1) (had : dist a d = 1)
    (hbc : dist b c = 1) (hbd : dist b d = 1) (hcd : dist c d = 1)
    (hxb : dist x b = 1) (hxc : dist x c = 1) (hxd : dist x d = 1)
    (hxa : x ≠ a) :
    x = (2 / 3 : ℝ) • (b + c + d) - a := by
  let bas := basisOfUnitRegTet hab hac had hbc hbd hcd
  have hbas : ∀ i, bas i = ![b - a, c - a, d - a] i := by
    intro i; simp [bas, basisOfUnitRegTet]
  let α := bas.repr (x - a) 0
  let β := bas.repr (x - a) 1
  let γ := bas.repr (x - a) 2
  have hxa_eq : x - a = α • (b - a) + β • (c - a) + γ • (d - a) := by
    have h := bas.sum_repr (x - a)
    rw [Fin.sum_univ_three] at h
    simpa [hbas, α, β, γ, add_assoc] using h.symm
  have hu : ‖b - a‖ = 1 := by rw [← dist_eq_norm', hab]
  have hv : ‖c - a‖ = 1 := by rw [← dist_eq_norm', hac]
  have hw : ‖d - a‖ = 1 := by rw [← dist_eq_norm', had]
  have huv : @inner ℝ P3 _ (b - a) (c - a) = 1 / 2 := by
    apply inner_eq_half_of_dist_one hu hv
    simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hbc
  have huw : @inner ℝ P3 _ (b - a) (d - a) = 1 / 2 := by
    apply inner_eq_half_of_dist_one hu hw
    simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hbd
  have hvw : @inner ℝ P3 _ (c - a) (d - a) = 1 / 2 := by
    apply inner_eq_half_of_dist_one hv hw
    simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hcd
  have hvu : @inner ℝ P3 _ (c - a) (b - a) = 1 / 2 := by rw [real_inner_comm]; exact huv
  have hwu : @inner ℝ P3 _ (d - a) (b - a) = 1 / 2 := by rw [real_inner_comm]; exact huw
  have hwv : @inner ℝ P3 _ (d - a) (c - a) = 1 / 2 := by rw [real_inner_comm]; exact hvw
  have hxb_eq : 2 * @inner ℝ P3 _ (x - a) (b - a) = ‖x - a‖ ^ 2 := by
    have h1 : ‖(x - a) - (b - a)‖ ^ 2 = 1 := by
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hxb, one_pow]
    have h2 := norm_sub_sq_real (x - a) (b - a)
    rw [h1, hu, one_pow] at h2
    linarith
  have hxc_eq : 2 * @inner ℝ P3 _ (x - a) (c - a) = ‖x - a‖ ^ 2 := by
    have h1 : ‖(x - a) - (c - a)‖ ^ 2 = 1 := by
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hxc, one_pow]
    have h2 := norm_sub_sq_real (x - a) (c - a)
    rw [h1, hv, one_pow] at h2
    linarith
  have hxd_eq : 2 * @inner ℝ P3 _ (x - a) (d - a) = ‖x - a‖ ^ 2 := by
    have h1 : ‖(x - a) - (d - a)‖ ^ 2 = 1 := by
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hxd, one_pow]
    have h2 := norm_sub_sq_real (x - a) (d - a)
    rw [h1, hw, one_pow] at h2
    linarith
  have hi_b : @inner ℝ P3 _ (x - a) (b - a) = α + (1 / 2) * β + (1 / 2) * γ := by
    rw [hxa_eq]
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow,
      hvu, hwu]
    ring
  have hi_c : @inner ℝ P3 _ (x - a) (c - a) = (1 / 2) * α + β + (1 / 2) * γ := by
    rw [hxa_eq]
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv, one_pow,
      huv, hwv]
    ring
  have hi_d : @inner ℝ P3 _ (x - a) (d - a) = (1 / 2) * α + (1 / 2) * β + γ := by
    rw [hxa_eq]
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hw, one_pow,
      huw, hvw]
    ring
  have hαβ : α = β := by linarith
  have hβγ : β = γ := by linarith
  have hnorm_sq : ‖x - a‖ ^ 2 = 6 * α ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hxa_eq, ← hβγ, ← hαβ]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, sq_abs, mul_pow,
      hu, hv, hw, one_pow, huv, huw, hvw, hvu, hwu, hwv]
    ring
  have hα_eq : 6 * α ^ 2 = 4 * α := by linarith
  have hα_ne : α ≠ 0 := by
    intro h0
    apply hxa
    rw [← sub_eq_zero]
    simp [hxa_eq, ← hβγ, ← hαβ, h0]
  have hα_val : α = 2 / 3 := by
    have : α * (3 * α - 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hα_ne
    · linarith
  have h_res : x - a = (2 / 3 : ℝ) • ((b - a) + (c - a) + (d - a)) := by
    rw [hxa_eq, ← hβγ, ← hαβ, hα_val, smul_add, smul_add]
  ext i
  have := congr_arg (fun p : P3 => p i) h_res
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this ⊢
  linarith

private lemma stack_symm {A B : Finset P3} (h : Stack A B) : Stack B A := by
  rcases h with ⟨hA, hB, hcard⟩
  refine ⟨hB, hA, ?_⟩
  rw [Finset.inter_comm]
  exact hcard

private lemma stack_exists_insert {A B : Finset P3} (h : Stack A B) :
    ∃ c ∈ A, ∃ d ∈ B, c ∉ A ∩ B ∧ d ∉ A ∩ B ∧ c ≠ d ∧
      A = insert c (A ∩ B) ∧ B = insert d (A ∩ B) ∧
      d = (2 / 3 : ℝ) • (∑ v ∈ A ∩ B, v) - c := by
  rcases h with ⟨⟨hAcard, hAdist⟩, ⟨hBcard, hBdist⟩, hIcard⟩
  have hAc : (A \ (A ∩ B)).card = 1 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hAcard, hIcard]
  have hBc : (B \ (A ∩ B)).card = 1 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hBcard, hIcard]
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hAc
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hBc
  have hc_mem : c ∈ A \ (A ∩ B) := by rw [hc_eq]; exact Finset.mem_singleton_self c
  have hd_mem : d ∈ B \ (A ∩ B) := by rw [hd_eq]; exact Finset.mem_singleton_self d
  rw [Finset.mem_sdiff] at hc_mem hd_mem
  rcases hc_mem with ⟨hcA, hcI⟩
  rcases hd_mem with ⟨hdB, hdI⟩
  have hcd : c ≠ d := by
    intro h_eq
    subst h_eq
    exact hcI (Finset.mem_inter.mpr ⟨hcA, hdB⟩)
  have hA_ins : A = insert c (A ∩ B) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_inter]
    constructor
    · intro hx
      by_cases hxB : x ∈ B
      · right; exact ⟨hx, hxB⟩
      · left
        have hx_sdiff : x ∈ A \ (A ∩ B) := Finset.mem_sdiff.mpr ⟨hx, fun h => hxB (Finset.mem_inter.mp h).2⟩
        rw [hc_eq, Finset.mem_singleton] at hx_sdiff
        exact hx_sdiff
    · rintro (rfl | ⟨hxA, _⟩)
      · exact hcA
      · exact hxA
  have hB_ins : B = insert d (A ∩ B) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_inter]
    constructor
    · intro hx
      by_cases hxA : x ∈ A
      · right; exact ⟨hxA, hx⟩
      · left
        have hx_sdiff : x ∈ B \ (A ∩ B) := Finset.mem_sdiff.mpr ⟨hx, fun h => hxA (Finset.mem_inter.mp h).1⟩
        rw [hd_eq, Finset.mem_singleton] at hx_sdiff
        exact hx_sdiff
    · rintro (rfl | ⟨_, hxB⟩)
      · exact hdB
      · exact hxB
  obtain ⟨u, v, w, huv, huw, hvw, hI_eq⟩ := Finset.card_eq_three.mp hIcard
  have huI : u ∈ A ∩ B := by rw [hI_eq]; simp
  have hvI : v ∈ A ∩ B := by rw [hI_eq]; simp
  have hwI : w ∈ A ∩ B := by rw [hI_eq]; simp
  have huA : u ∈ A := (Finset.mem_inter.mp huI).1
  have hvA : v ∈ A := (Finset.mem_inter.mp hvI).1
  have hwA : w ∈ A := (Finset.mem_inter.mp hwI).1
  have huB : u ∈ B := (Finset.mem_inter.mp huI).2
  have hvB : v ∈ B := (Finset.mem_inter.mp hvI).2
  have hwB : w ∈ B := (Finset.mem_inter.mp hwI).2
  have hcu : c ≠ u := fun h => hcI (h ▸ huI)
  have hcv : c ≠ v := fun h => hcI (h ▸ hvI)
  have hcw : c ≠ w := fun h => hcI (h ▸ hwI)
  have hdu : d ≠ u := fun h => hdI (h ▸ huI)
  have hdv : d ≠ v := fun h => hdI (h ▸ hvI)
  have hdw : d ≠ w := fun h => hdI (h ▸ hwI)
  have hd_refl : d = (2 / 3 : ℝ) • (u + v + w) - c :=
    reflection_unique (hAdist c hcA u huA hcu) (hAdist c hcA v hvA hcv) (hAdist c hcA w hwA hcw)
      (hAdist u huA v hvA huv) (hAdist u huA w hwA huw) (hAdist v hvA w hwA hvw)
      (hBdist d hdB u huB hdu) (hBdist d hdB v hvB hdv) (hBdist d hdB w hwB hdw) hcd.symm
  have hsum : ∑ x ∈ A ∩ B, x = u + v + w := by
    rw [hI_eq, Finset.sum_insert (by simp [huv, huw]), Finset.sum_insert (by simp [hvw]),
      Finset.sum_singleton, add_assoc]
  exact ⟨c, hcA, d, hdB, hcI, hdI, hcd, hA_ins, hB_ins, by rw [hsum]; exact hd_refl⟩

end Geometry

section Chains

private lemma exists_chain_of_reflTransGen {S S' : Finset P3} (h : Relation.ReflTransGen Stack S S') :
    ∃ L : List (Finset P3), L.head? = some S ∧ L.getLast? = some S' ∧ L.IsChain Stack := by
  induction h with
  | refl => exact ⟨[S], rfl, rfl, List.isChain_singleton S⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨L, hhead, hlast, hchain⟩
    refine ⟨L ++ [c], ?_, ?_, ?_⟩
    · cases L with
      | nil => simp at hhead
      | cons x xs => simpa using hhead
    · simp
    · rw [List.isChain_append]
      refine ⟨hchain, List.isChain_singleton c, ?_⟩
      intro x hx y hy
      simp only [hlast, List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
      subst hx; subst hy
      exact hbc

private lemma isChain_getElem {α : Type*} {R : α → α → Prop} {L : List α} (h : L.IsChain R)
    {i : ℕ} (hi : i + 1 < L.length) : R L[i] L[i + 1] := by
  exact List.isChain_iff_getElem.mp h i hi

private lemma nonbacktracking_chain {S S' : Finset P3} (h : Relation.ReflTransGen Stack S S') (hne : S ≠ S') :
    ∃ L : List (Finset P3), L.head? = some S ∧ L.getLast? = some S' ∧ L.length ≥ 2 ∧
      L.IsChain Stack ∧ ∀ i, (hi : i + 2 < L.length) → L[i] ≠ L[i + 2] := by
  classical
  have hex : ∃ n, ∃ L : List (Finset P3),
      L.length = n ∧ L.head? = some S ∧ L.getLast? = some S' ∧ L.IsChain Stack := by
    obtain ⟨L, h1, h2, h3⟩ := exists_chain_of_reflTransGen h
    exact ⟨L.length, L, rfl, h1, h2, h3⟩
  let n := Nat.find hex
  obtain ⟨L, hlen, hhead, hlast, hchain⟩ := Nat.find_spec hex
  have hlen2 : L.length ≥ 2 := by
    by_contra hlt
    have hcases : L.length = 0 ∨ L.length = 1 := by omega
    rcases hcases with h0 | h1
    · rw [List.length_eq_zero_iff] at h0; subst h0; simp at hhead
    · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp h1
      simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
      exact hne (hhead.symm.trans hlast)
  refine ⟨L, hhead, hlast, hlen2, hchain, ?_⟩
  intro i hi heq
  let L' := L.take (i + 1) ++ L.drop (i + 3)
  have hL'_len : L'.length < n := by
    simp only [L', List.length_append, List.length_take, List.length_drop]
    omega
  have hL'_head : L'.head? = some S := by
    have htake_ne : L.take (i + 1) ≠ [] := by
      intro h0
      have := congr_arg List.length h0
      simp only [List.length_take, List.length_nil] at this
      omega
    rw [List.head?_append_of_ne_nil _ htake_ne]
    cases L with
    | nil => simp at hhead
    | cons x xs => simpa using hhead
  have hL'_last : L'.getLast? = some S' := by
    by_cases hdrop : L.drop (i + 3) = []
    · have hi3 : i + 3 = L.length := by
        have := congr_arg List.length hdrop
        simp only [List.length_drop, List.length_nil] at this
        omega
      have hL'_eq : L' = L.take (i + 1) := by simp [L', hdrop]
      rw [hL'_eq]
      have hne_take : L.take (i + 1) ≠ [] := by
        intro h0
        have := congr_arg List.length h0
        simp only [List.length_take, List.length_nil] at this
        omega
      rw [List.getLast?_eq_some_getLast hne_take]
      congr 1
      have hne_L : L ≠ [] := by
        intro h0; subst h0; simp at hhead
      have hlast_L : L[L.length - 1] = S' := by
        rw [List.getLast?_eq_some_getLast hne_L, Option.some.injEq, List.getLast_eq_getElem] at hlast
        exact hlast
      rw [List.getLast_eq_getElem]
      have hlen_take : (L.take (i + 1)).length = i + 1 := by
        rw [List.length_take]; omega
      simp only [hlen_take, Nat.add_sub_cancel, List.getElem_take]
      rw [heq]
      have : i + 2 = L.length - 1 := by omega
      simp only [this, hlast_L]
    · rw [List.getLast?_append_of_ne_nil _ hdrop]
      rw [List.getLast?_drop]
      have : L.length > i + 3 := by
        by_contra hle
        apply hdrop
        rw [List.drop_eq_nil_iff]
        omega
      simp only [if_neg (by omega : ¬ L.length ≤ i + 3)]
      exact hlast
  have hL'_chain : L'.IsChain Stack := by
    rw [List.isChain_append]
    refine ⟨hchain.take (i + 1), hchain.drop (i + 3), ?_⟩
    intro x hx y hy
    have hne_take : L.take (i + 1) ≠ [] := by
      intro h0
      have := congr_arg List.length h0
      simp only [List.length_take, List.length_nil] at this
      omega
    have hdrop_ne : L.drop (i + 3) ≠ [] := by
      intro h0
      rw [h0] at hy
      simp at hy
    have hi3 : i + 3 < L.length := by
      by_contra hle
      apply hdrop_ne
      rw [List.drop_eq_nil_iff]
      omega
    have hx_eq : x = L[i] := by
      rw [List.getLast?_eq_some_getLast hne_take, Option.mem_def, Option.some.injEq,
        List.getLast_eq_getElem] at hx
      have hlen_take : (L.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
      simp only [hlen_take, Nat.add_sub_cancel, List.getElem_take] at hx
      exact hx.symm
    have hy_eq : y = L[i + 3] := by
      rw [List.head?_drop, List.getElem?_eq_getElem hi3] at hy
      simp only [Option.mem_def, Option.some.injEq] at hy
      exact hy.symm
    subst hx_eq; subst hy_eq
    rw [heq]
    exact isChain_getElem hchain hi3
  exact Nat.find_min hex hL'_len ⟨L', rfl, hL'_head, hL'_last, hL'_chain⟩

end Chains

section ThreeAdic

private lemma chain_barycenter_ne (L : List (Finset P3)) (hlen : L.length ≥ 2)
    (hchain : L.IsChain Stack) (hnoback : ∀ i, (hi : i + 2 < L.length) → L[i] ≠ L[i + 2]) :
    barycenter L[0] ≠ barycenter L[L.length - 1] := by
  classical
  have h01 : Stack L[0] L[1] := isChain_getElem hchain (by omega)
  obtain ⟨v₀, v₁, v₂, v₃, hv01, hv02, hv03, hv12, hv13, hv23, hL0⟩ :=
    Finset.card_eq_four.mp h01.1.1
  have hv₀ : v₀ ∈ L[0] := by rw [hL0]; simp
  have hv₁ : v₁ ∈ L[0] := by rw [hL0]; simp
  have hv₂ : v₂ ∈ L[0] := by rw [hL0]; simp
  have hv₃ : v₃ ∈ L[0] := by rw [hL0]; simp
  let hdist := h01.1.2
  let bas := basisOfUnitRegTet
    (hdist v₀ hv₀ v₁ hv₁ hv01) (hdist v₀ hv₀ v₂ hv₂ hv02) (hdist v₀ hv₀ v₃ hv₃ hv03)
    (hdist v₁ hv₁ v₂ hv₂ hv12) (hdist v₁ hv₁ v₃ hv₃ hv13) (hdist v₂ hv₂ v₃ hv₃ hv23)
  let linCoords : P3 → (Fin 3 → ℝ) := fun x j => bas.repr (x - v₀) j
  have hbas_eq : ∀ i, bas i = ![v₁ - v₀, v₂ - v₀, v₃ - v₀] i := by
    intro i; simp [bas, basisOfUnitRegTet]
  have hlc_v₀ : ∀ j, linCoords v₀ j = 0 := by
    intro j; simp [linCoords]
  have hlc_v₁ : ∀ j, linCoords v₁ j = if j = 0 then 1 else 0 := by
    intro j
    have h1 : v₁ - v₀ = bas 0 := by rw [hbas_eq 0]; rfl
    change bas.repr (v₁ - v₀) j = _
    rw [h1, bas.repr_self_apply]
    simp only [eq_comm (a := (0 : Fin 3))]
  have hlc_v₂ : ∀ j, linCoords v₂ j = if j = 1 then 1 else 0 := by
    intro j
    have h2 : v₂ - v₀ = bas 1 := by rw [hbas_eq 1]; rfl
    change bas.repr (v₂ - v₀) j = _
    rw [h2, bas.repr_self_apply]
    simp only [eq_comm (a := (1 : Fin 3))]
  have hlc_v₃ : ∀ j, linCoords v₃ j = if j = 2 then 1 else 0 := by
    intro j
    have h3 : v₃ - v₀ = bas 2 := by rw [hbas_eq 2]; rfl
    change bas.repr (v₃ - v₀) j = _
    rw [h3, bas.repr_self_apply]
    simp only [eq_comm (a := (2 : Fin 3))]
  have hlc_refl : ∀ (I : Finset P3), I.card = 3 → ∀ c : P3, ∀ j : Fin 3,
      linCoords ((2 / 3 : ℝ) • (∑ x ∈ I, x) - c) j =
        (2 / 3 : ℝ) * (∑ x ∈ I, linCoords x j) - linCoords c j := by
    intro I hI c j
    have hsub : (2 / 3 : ℝ) • (∑ x ∈ I, x) - c - v₀ =
        (2 / 3 : ℝ) • (∑ x ∈ I, (x - v₀)) - (c - v₀) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hI, ← Nat.cast_smul_eq_nsmul ℝ]
      push_cast
      module
    change bas.coord j (((2 / 3 : ℝ) • (∑ x ∈ I, x) - c) - v₀) = _
    rw [hsub, map_sub, map_smul, map_sum]
    rfl
  have hL0_sum : ∀ j : Fin 3, ∑ x ∈ L[0], linCoords x j = 1 := by
    intro j
    rw [hL0, Finset.sum_insert (by simp [hv01, hv02, hv03]),
      Finset.sum_insert (by simp [hv12, hv13]),
      Finset.sum_insert (by simp [hv23]), Finset.sum_singleton]
    fin_cases j <;> simp [hlc_v₀, hlc_v₁, hlc_v₂, hlc_v₃]
  have hL0_int : ∀ x ∈ L[0], ∃ f : Fin 3 → ℤ, ∀ j, linCoords x j = f j := by
    intro x hx
    rw [hL0] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨fun _ => 0, fun j => by simp [hlc_v₀]⟩
    · exact ⟨fun j => if j = 0 then 1 else 0, fun j => by
        rw [hlc_v₁]; split_ifs <;> simp <;> assumption⟩
    · exact ⟨fun j => if j = 1 then 1 else 0, fun j => by
        rw [hlc_v₂]; split_ifs <;> simp <;> assumption⟩
    · exact ⟨fun j => if j = 2 then 1 else 0, fun j => by
        rw [hlc_v₃]; split_ifs <;> simp <;> assumption⟩
  have h_inv : ∀ (k : ℕ), 1 ≤ k → (hkl : k < L.length) →
      ∃ a ∈ L[k], a ∉ L[k - 1]'(by omega) ∧
        (∃ f : Fin 3 → ℤ, (∀ j, (3 : ℝ) ^ k * linCoords a j = f j) ∧ ∃ j, ¬ (3 ∣ f j)) ∧
        (∀ x ∈ L[k], x ≠ a → ∃ f : Fin 3 → ℤ, ∀ j, (3 : ℝ) ^ (k - 1) * linCoords x j = f j) := by
    intro k hk1 hkl
    induction k, hk1 using Nat.le_induction with
    | base =>
      obtain ⟨c, hc0, d, hd1, hcI, hdI, hcd, hL0_ins, hL1_ins, hd_eq⟩ :=
        stack_exists_insert (isChain_getElem hchain (by omega))
      refine ⟨d, hd1, fun hd0 => hdI (Finset.mem_inter.mpr ⟨hd0, hd1⟩), ?_, ?_⟩
      · have hIcard : (L[0] ∩ L[1]).card = 3 := h01.2.2
        have hd_lc : ∀ j, (3 : ℝ) ^ 1 * linCoords d j =
            2 * (∑ x ∈ L[0] ∩ L[1], linCoords x j) - 3 * linCoords c j := by
          intro j
          rw [hd_eq, hlc_refl (L[0] ∩ L[1]) hIcard c j]
          ring
        have hI_sum : ∀ j, ∑ x ∈ L[0] ∩ L[1], linCoords x j = 1 - linCoords c j := by
          intro j
          have := hL0_sum j
          nth_rw 1 [hL0_ins] at this
          rw [Finset.sum_insert hcI] at this
          linarith
        obtain ⟨fc, hfc⟩ := hL0_int c hc0
        refine ⟨fun j => 2 - 5 * fc j, ?_, ?_⟩
        · intro j
          rw [hd_lc j, hI_sum j, hfc j]
          push_cast; ring
        · have hc_cases : c = v₀ ∨ c = v₁ ∨ c = v₂ ∨ c = v₃ := by
            rw [hL0] at hc0
            simpa only [Finset.mem_insert, Finset.mem_singleton] using hc0
          rcases hc_cases with rfl | rfl | rfl | rfl
          · refine ⟨0, ?_⟩
            have h0 : (fc 0 : ℝ) = 0 := by rw [← hfc 0, hlc_v₀]
            have hf : fc 0 = 0 := by exact_mod_cast h0
            change ¬ (3 : ℤ) ∣ 2 - 5 * fc 0
            rw [hf]
            norm_num
          · refine ⟨1, ?_⟩
            have h0 : (fc 1 : ℝ) = 0 := by rw [← hfc 1, hlc_v₁]; simp
            have hf : fc 1 = 0 := by exact_mod_cast h0
            change ¬ (3 : ℤ) ∣ 2 - 5 * fc 1
            rw [hf]
            norm_num
          · refine ⟨0, ?_⟩
            have h0 : (fc 0 : ℝ) = 0 := by rw [← hfc 0, hlc_v₂]; simp
            have hf : fc 0 = 0 := by exact_mod_cast h0
            change ¬ (3 : ℤ) ∣ 2 - 5 * fc 0
            rw [hf]
            norm_num
          · refine ⟨0, ?_⟩
            have h0 : (fc 0 : ℝ) = 0 := by rw [← hfc 0, hlc_v₃]; simp
            have hf : fc 0 = 0 := by exact_mod_cast h0
            change ¬ (3 : ℤ) ∣ 2 - 5 * fc 0
            rw [hf]
            norm_num
      · intro x hx hxd
        have hxI : x ∈ L[0] ∩ L[1] := by
          rw [hL1_ins, Finset.mem_insert] at hx
          exact hx.resolve_left hxd
        obtain ⟨fx, hfx⟩ := hL0_int x (Finset.mem_inter.mp hxI).1
        exact ⟨fx, fun j => by simp [hfx j]⟩
    | succ k hk1 ih =>
      obtain ⟨ak, hak_mem, hak_not_prev, ⟨fak, hfak_eq, j₀, hj₀⟩, h_other⟩ := ih (by omega)
      have hkk1 : Stack L[k] L[k + 1] := isChain_getElem hchain (by omega)
      obtain ⟨c, hck, d, hdk1, hcI, hdI, hcd, hLk_ins, hLk1_ins, hd_eq⟩ :=
        stack_exists_insert hkk1
      -- Removing the newest vertex would reflect it back across the previous shared face.
      have hc_ne_ak : c ≠ ak := by
        intro hc_eq
        subst hc_eq
        have hprev_k : Stack L[k] L[k - 1] := by
          apply stack_symm
          simpa only [Nat.sub_add_cancel hk1] using
            (isChain_getElem hchain (i := k - 1) (by omega))
        obtain ⟨c', hc'k, d', hd'prev, hc'I, hd'I, hc'd', hLk_ins', hLprev_ins, hd'_eq⟩ :=
          stack_exists_insert hprev_k
        have hc'_eq : c' = c := by
          rw [hLk_ins', Finset.mem_insert] at hck
          exact (hck.resolve_right fun hx => hak_not_prev (Finset.mem_inter.mp hx).2).symm
        have hI_eq : L[k] ∩ L[k - 1] = L[k] ∩ L[k + 1] := by
          have hleft := congrArg (fun A : Finset P3 => A.erase c') hLk_ins'
          have hright := congrArg (fun A : Finset P3 => A.erase c) hLk_ins
          simp only [Finset.erase_insert hc'I] at hleft
          simp only [Finset.erase_insert hcI] at hright
          rw [hc'_eq] at hleft
          exact hleft.symm.trans hright
        have hd'_eq_d : d' = d := by
          rw [hd'_eq, hI_eq, hc'_eq, ← hd_eq]
        have hLprev_eq : L[k - 1] = L[k + 1] := by
          rw [hLprev_ins, hI_eq, hd'_eq_d, ← hLk1_ins]
        exact hnoback (k - 1) (by omega) (by convert hLprev_eq using 2; omega)
      have hak_I : ak ∈ L[k] ∩ L[k + 1] := by
        rw [hLk_ins, Finset.mem_insert] at hak_mem
        exact hak_mem.resolve_left hc_ne_ak.symm
      obtain ⟨fc, hfc⟩ := h_other c hck hc_ne_ak
      let I_erase := (L[k] ∩ L[k + 1]).erase ak
      have h_erase_int : ∀ x ∈ I_erase, ∃ fx : Fin 3 → ℤ, ∀ j, (3 : ℝ) ^ (k - 1) * linCoords x j = fx j := by
        intro x hx
        have hx_erase := Finset.mem_erase.mp hx
        exact h_other x (Finset.mem_inter.mp hx_erase.2).1 hx_erase.1
      choose f_erase hf_erase using fun x (hx : x ∈ I_erase) => h_erase_int x hx
      let sum_erase : Fin 3 → ℤ := fun j => ∑ x ∈ I_erase.attach, f_erase x.1 x.2 j
      have hsum_erase_eq : ∀ j, (3 : ℝ) ^ (k - 1) * (∑ x ∈ I_erase, linCoords x j) = sum_erase j := by
        intro j
        rw [Finset.mul_sum, ← Finset.sum_attach I_erase]
        simp only [sum_erase, Int.cast_sum]
        apply Finset.sum_congr rfl
        intro x _
        exact hf_erase x.1 x.2 j
      refine ⟨d, hdk1, fun hdk => hdI (Finset.mem_inter.mpr ⟨hdk, hdk1⟩), ?_, ?_⟩
      · refine ⟨fun j => 2 * fak j + 6 * sum_erase j - 9 * fc j, ?_, ?_⟩
        · intro j
          have hd_lc : linCoords d j = (2 / 3 : ℝ) * (∑ x ∈ L[k] ∩ L[k + 1], linCoords x j) - linCoords c j := by
            rw [hd_eq, hlc_refl (L[k] ∩ L[k + 1]) hkk1.2.2 c j]
          have hI_j : ∑ x ∈ L[k] ∩ L[k + 1], linCoords x j = linCoords ak j + ∑ x ∈ I_erase, linCoords x j := by
            rw [← Finset.add_sum_erase (L[k] ∩ L[k + 1]) (fun x => linCoords x j) hak_I]
          have hpow1 : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := by ring
          have hpow2 : (3 : ℝ) ^ k = 3 * (3 : ℝ) ^ (k - 1) := by
            cases k with
            | zero => omega
            | succ m => simp [pow_succ, mul_comm]
          rw [hd_lc, hI_j]
          calc (3 : ℝ) ^ (k + 1) * ((2 / 3 : ℝ) * (linCoords ak j + ∑ x ∈ I_erase, linCoords x j) - linCoords c j)
              = 2 * ((3 : ℝ) ^ k * linCoords ak j) + 6 * ((3 : ℝ) ^ (k - 1) * ∑ x ∈ I_erase, linCoords x j) -
                  9 * ((3 : ℝ) ^ (k - 1) * linCoords c j) := by
                rw [hpow1, hpow2]; ring
            _ = (2 * fak j + 6 * sum_erase j - 9 * fc j : ℤ) := by
                rw [hfak_eq j, hsum_erase_eq j, hfc j]; push_cast; ring
        · refine ⟨j₀, ?_⟩
          change ¬ (3 : ℤ) ∣ 2 * fak j₀ + 6 * sum_erase j₀ - 9 * fc j₀
          omega
      · intro x hx hxd
        have hxI : x ∈ L[k] ∩ L[k + 1] := by
          rw [hLk1_ins, Finset.mem_insert] at hx
          exact hx.resolve_left hxd
        by_cases hxak : x = ak
        · subst hxak
          exact ⟨fak, fun j => by simpa using hfak_eq j⟩
        · obtain ⟨fx, hfx⟩ := h_other x (Finset.mem_inter.mp hxI).1 hxak
          have hpow2 : (3 : ℝ) ^ k = 3 * (3 : ℝ) ^ (k - 1) := by
            cases k with
            | zero => omega
            | succ m => simp [pow_succ, mul_comm]
          exact ⟨fun j => 3 * fx j, fun j => by
            simp only [Nat.add_sub_cancel, hpow2, mul_assoc, hfx j, Int.cast_mul, Int.cast_ofNat]⟩

  let k := L.length - 1
  have hk1 : 1 ≤ k := by omega
  have hkl : k < L.length := by omega
  obtain ⟨ak, hak_mem, _, ⟨fak, hfak_eq, j₀, hj₀⟩, h_other⟩ := h_inv k hk1 hkl
  intro hbar
  have hsum_eq : ∑ x ∈ L[0], x = ∑ x ∈ L[k], x := by
    have := congr_arg (fun p : P3 => (4 : ℝ) • p) hbar
    simpa [barycenter, smul_smul] using this
  have hlc_sum_eq : ∑ x ∈ L[0], linCoords x j₀ = ∑ x ∈ L[k], linCoords x j₀ := by
    have hk_card : L[k].card = 4 := by
      have hstep : Stack L[k - 1] L[k] := by
        simpa only [Nat.sub_add_cancel hk1] using
          (isChain_getElem hchain (i := k - 1) (by omega))
      exact hstep.2.1.1
    have hcoords (A : Finset P3) (hA : A.card = 4) :
        (∑ x ∈ A, linCoords x j₀) = bas.coord j₀ ((∑ x ∈ A, x) - (4 : ℝ) • v₀) := by
      change (∑ x ∈ A, bas.coord j₀ (x - v₀)) = _
      rw [← map_sum, Finset.sum_sub_distrib, Finset.sum_const, hA,
        ← Nat.cast_smul_eq_nsmul ℝ]
      rfl
    rw [hcoords _ h01.1.1, hcoords _ hk_card, hsum_eq]
  have h_lhs : (3 : ℝ) ^ k * (∑ x ∈ L[0], linCoords x j₀) = ((3 ^ k : ℤ) : ℝ) := by
    simp [hL0_sum j₀]
  have hk_succ : k - 1 + 1 = k := by omega
  have hpow : (3 : ℝ) ^ k = 3 * (3 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [← hk_succ, pow_succ, mul_comm]
  let Lk_erase := L[k].erase ak
  have h_other_int : ∀ x ∈ Lk_erase, ∃ fx : Fin 3 → ℤ, ∀ j, (3 : ℝ) ^ (k - 1) * linCoords x j = fx j := by
    intro x hx
    exact h_other x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1
  choose f_rem hf_rem using fun x (hx : x ∈ Lk_erase) => h_other_int x hx
  let sum_rem : ℤ := ∑ x ∈ Lk_erase.attach, f_rem x.1 x.2 j₀
  have h_rhs : (3 : ℝ) ^ k * (∑ x ∈ L[k], linCoords x j₀) = ((fak j₀ + 3 * sum_rem : ℤ) : ℝ) := by
    rw [← Finset.add_sum_erase L[k] (fun x => linCoords x j₀) hak_mem, mul_add, hfak_eq j₀]
    have h_scaled_sum : (3 : ℝ) ^ (k - 1) * (∑ x ∈ Lk_erase, linCoords x j₀) = (sum_rem : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_attach Lk_erase]
      simp only [sum_rem, Int.cast_sum]
      exact Finset.sum_congr rfl fun x _ => hf_rem x.1 x.2 j₀
    change (fak j₀ : ℝ) + (3 : ℝ) ^ k * (∑ x ∈ Lk_erase, linCoords x j₀) = _
    rw [hpow, mul_assoc, h_scaled_sum]
    push_cast
    rfl
  rw [hlc_sum_eq, h_rhs] at h_lhs
  have hint_eq : (3 ^ k : ℤ) = fak j₀ + 3 * sum_rem := by exact_mod_cast h_lhs.symm
  have h3_div : (3 : ℤ) ∣ (3 ^ k : ℤ) := by
    refine ⟨3 ^ (k - 1), ?_⟩
    conv_lhs => rw [← hk_succ, pow_succ, mul_comm]
  rw [hint_eq] at h3_div
  omega

end ThreeAdic

theorem OMA.solution : type_of% @OMA.S_mo_501423.main := by
  intro T₀ _ S S' hS hS' hbar
  by_contra hne
  have hS_rev : Relation.ReflTransGen Stack S T₀ := by
    clear hS' hbar hne
    induction hS with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (stack_symm hbc)) ih
  have hSS' : Relation.ReflTransGen Stack S S' := Relation.ReflTransGen.trans hS_rev hS'
  obtain ⟨L, hhead, hlast, hlen, hchain, hnoback⟩ := nonbacktracking_chain hSS' hne
  have hne_L : L ≠ [] := by intro h0; subst h0; simp at hlen
  have h0_eq : L[0] = S := by
    cases L with
    | nil => contradiction
    | cons x xs => simpa using hhead
  have hlast_eq : L[L.length - 1] = S' := by
    rw [List.getLast?_eq_some_getLast hne_L, Option.some.injEq, List.getLast_eq_getElem] at hlast
    exact hlast
  rw [← h0_eq, ← hlast_eq] at hbar
  exact chain_barycenter_ne L hlen hchain hnoback hbar
