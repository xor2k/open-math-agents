import OMAStatements.S_mo_327780
import Mathlib

open Filter Topology

namespace P327780

lemma abstract_main {X : Type} [MetricSpace X] (S : Set X) (f : X → ℝ) (hf : ContinuousOn f S)
    (F : ℝ → Set X) (F0 : Set X) (hF0 : IsCompact F0) (hne : F0.Nonempty)
    (hFS : ∀ ε, 0 < ε → F ε ⊆ S) (hF0S : F0 ⊆ S) (hsub : ∀ ε, 0 < ε → F0 ⊆ F ε)
    (hcpt : ∀ ε, 0 < ε → IsCompact (F ε))
    (hP : ∀ U, IsOpen U → F0 ⊆ U → ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε ⊆ U) :
    (∀ ε : ℝ, 0 < ε → ∃ P ∈ F ε, IsMinOn f (F ε) P) ∧
    Tendsto (fun ε => sInf (f '' F ε)) (𝓝[>] 0) (𝓝 (sInf (f '' F0))) ∧
    ∀ Pε : ℝ → X,
      (∀ ε : ℝ, 0 < ε → Pε ε ∈ F ε ∧ IsMinOn f (F ε) (Pε ε)) →
      Tendsto (fun ε => Metric.infDist (Pε ε) {P | P ∈ F0 ∧ IsMinOn f F0 P}) (𝓝[>] 0) (𝓝 0) ∧
      ∀ Pstar : X, {P | P ∈ F0 ∧ IsMinOn f F0 P} = {Pstar} → Tendsto Pε (𝓝[>] 0) (𝓝 Pstar) := by
  have hmin : ∀ ε, 0 < ε → ∃ P ∈ F ε, IsMinOn f (F ε) P := fun ε hε =>
    (hcpt ε hε).exists_isMinOn ((hne.mono (hsub ε hε))) (hf.mono (hFS ε hε))
  obtain ⟨x0, hx0, hx0min⟩ := hF0.exists_isMinOn hne (hf.mono hF0S)
  have hm0 : sInf (f '' F0) = f x0 :=
    (IsLeast.csInf_eq ⟨Set.mem_image_of_mem f hx0, Set.forall_mem_image.2 hx0min⟩)
  have hvε : ∀ ε, 0 < ε → ∀ P ∈ F ε, IsMinOn f (F ε) P → sInf (f '' F ε) = f P := fun ε _ P hP hPm =>
    (IsLeast.csInf_eq ⟨Set.mem_image_of_mem f hP, Set.forall_mem_image.2 hPm⟩)
  -- open sets from continuity
  have hopen : ∀ a : ℝ, ∃ V, IsOpen V ∧ V ∩ S = {x | a < f x} ∩ S := by
    intro a
    obtain ⟨V, hV, hVeq⟩ := (continuousOn_iff'.1 hf) (Set.Ioi a) isOpen_Ioi
    exact ⟨V, hV, by rw [← hVeq]; rfl⟩
  refine ⟨hmin, ?_, ?_⟩
  · rw [hm0]
    rw [tendsto_order]
    constructor
    · intro a ha
      obtain ⟨V, hV, hVS⟩ := hopen a
      have hsubV : F0 ⊆ V := by
        intro x hx
        have : x ∈ V ∩ S := by
          rw [hVS]; exact ⟨lt_of_lt_of_le ha (hx0min hx), hF0S hx⟩
        exact this.1
      filter_upwards [hP V hV hsubV, self_mem_nhdsWithin] with ε hε hεpos
      obtain ⟨P, hP, hPm⟩ := hmin ε hεpos
      rw [hvε ε hεpos P hP hPm]
      have : P ∈ V ∩ S := ⟨hε hP, hFS ε hεpos hP⟩
      rw [hVS] at this
      exact this.1
    · intro b hb
      filter_upwards [self_mem_nhdsWithin] with ε hεpos
      obtain ⟨P, hP, hPm⟩ := hmin ε hεpos
      rw [hvε ε hεpos P hP hPm]
      exact lt_of_le_of_lt (hPm (hsub ε hεpos hx0)) hb
  · intro Pε hPε
    set A := {P | P ∈ F0 ∧ IsMinOn f F0 P} with hA
    have hAne : A.Nonempty := ⟨x0, hx0, hx0min⟩
    have hconv : Tendsto (fun ε => Metric.infDist (Pε ε) A) (𝓝[>] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      obtain ⟨V, hV, hVS⟩ := hopen (f x0)
      have hU : IsOpen (Metric.thickening δ A ∪ V) := Metric.isOpen_thickening.union hV
      have hsubU : F0 ⊆ Metric.thickening δ A ∪ V := by
        intro x hx
        by_cases hxA : x ∈ A
        · exact Or.inl (Metric.self_subset_thickening hδ A hxA)
        · right
          have hlt : f x0 < f x := by
            rcases (show f x0 ≤ f x from hx0min hx).lt_or_eq with h | h
            · exact h
            · exfalso; apply hxA
              refine ⟨hx, fun y hy => ?_⟩
              rw [← show f x0 = f x from h]
              exact hx0min hy
          have : x ∈ V ∩ S := by rw [hVS]; exact ⟨hlt, hF0S hx⟩
          exact this.1
      filter_upwards [hP _ hU hsubU, self_mem_nhdsWithin] with ε hε hεpos
      obtain ⟨hPin, hPmin⟩ := hPε ε hεpos
      have hle : f (Pε ε) ≤ f x0 := hPmin (hsub ε hεpos hx0)
      rcases hε hPin with h | h
      · rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
        exact (Metric.mem_thickening_iff_infDist_lt hAne).1 h
      · exfalso
        have : Pε ε ∈ V ∩ S := ⟨h, hFS ε hεpos hPin⟩
        rw [hVS] at this
        exact absurd this.1 (not_lt.2 hle)
    refine ⟨hconv, fun Pstar hstar => ?_⟩
    rw [hstar] at hconv
    rw [tendsto_iff_dist_tendsto_zero]
    simpa [Metric.infDist_singleton] using hconv

open OMA.S_mo_327780

noncomputable def obj {n : ℕ} (p ε : ℝ) (π : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (cost p i j * π i j + ε * (π i j * (Real.log (π i j) - 1)))

noncomputable def ent {n : ℕ} (π : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, π i j * (Real.log (π i j) - 1)

lemma obj_split {n : ℕ} (p ε : ℝ) (π : Fin n → Fin n → ℝ) :
    obj p ε π = obj p 0 π + ε * ent π := by
  simp [obj, ent, Finset.sum_add_distrib, Finset.mul_sum]

lemma W_eq {n : ℕ} (p : ℝ) (P Q : Fin n → ℝ) : W p P Q = Wreg p 0 P Q := by
  simp [W, Wreg]

lemma obj_cont {n : ℕ} (p ε : ℝ) : Continuous (obj (n := n) p ε) := by
  unfold obj
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have h1 : Continuous fun π : Fin n → Fin n → ℝ => π i j :=
    (continuous_apply j).comp (continuous_apply i)
  have h2 : Continuous fun π : Fin n → Fin n → ℝ => π i j * (Real.log (π i j) - 1) := by
    simp_rw [mul_sub, mul_one]
    exact (Real.continuous_mul_log.comp h1).sub h1
  exact (continuous_const.mul h1).add (continuous_const.mul h2)

lemma coup_le_one {n : ℕ} {P Q : Fin n → ℝ} (hQ : Q ∈ simplex n) {π : Fin n → Fin n → ℝ}
    (hπ : π ∈ couplings P Q) (i j : Fin n) : π i j ≤ 1 := by
  calc π i j ≤ ∑ i', π i' j := Finset.single_le_sum (fun i' _ => hπ.1 i' j) (Finset.mem_univ i)
    _ = Q j := hπ.2.2 j
    _ ≤ ∑ j', Q j' := Finset.single_le_sum (fun j' _ => hQ.1 j') (Finset.mem_univ j)
    _ = 1 := hQ.2

lemma simp_le_one {n : ℕ} {P : Fin n → ℝ} (hP : P ∈ simplex n) (i : Fin n) : P i ≤ 1 := by
  calc P i ≤ ∑ j', P j' := Finset.single_le_sum (fun j' _ => hP.1 j') (Finset.mem_univ i)
    _ = 1 := hP.2

lemma ent_le {n : ℕ} {P Q : Fin n → ℝ} (hQ : Q ∈ simplex n) {π : Fin n → Fin n → ℝ}
    (hπ : π ∈ couplings P Q) : ent π ≤ 0 := by
  unfold ent
  refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
  have h0 := hπ.1 i j
  have h1 := coup_le_one hQ hπ i j
  have := Real.mul_log_nonpos h0 h1
  nlinarith

lemma ent_ge {n : ℕ} {P Q : Fin n → ℝ} {π : Fin n → Fin n → ℝ}
    (hπ : π ∈ couplings P Q) : -((n : ℝ) * n) ≤ ent π := by
  unfold ent
  have : -((n : ℝ) * n) = ∑ i : Fin n, ∑ j : Fin n, (-1 : ℝ) := by simp
  rw [this]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have := Real.self_sub_one_le_mul_log (hπ.1 i j)
  nlinarith

lemma coup_compact {n : ℕ} (P : Fin n → ℝ) {Q : Fin n → ℝ} (hQ : Q ∈ simplex n) :
    IsCompact (couplings P Q) := by
  apply IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
  · have : couplings P Q = {π : Fin n → Fin n → ℝ | ∀ i j, 0 ≤ π i j} ∩
        {π | ∀ i, ∑ j, π i j = P i} ∩ {π | ∀ j, ∑ i, π i j = Q j} := by
      ext π; simp [couplings, and_assoc]
    rw [this]
    refine (IsClosed.inter ?_ ?_).inter ?_
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  · intro π hπ
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
    exact fun i j => ⟨hπ.1 i j, coup_le_one hQ hπ i j⟩

lemma coup_nonempty {n : ℕ} {P Q : Fin n → ℝ} (hP : P ∈ simplex n) (hQ : Q ∈ simplex n) :
    (couplings P Q).Nonempty := by
  refine ⟨fun i j => P i * Q j, fun i j => mul_nonneg (hP.1 i) (hQ.1 j), fun i => ?_, fun j => ?_⟩
  · rw [← Finset.mul_sum, hQ.2, mul_one]
  · rw [← Finset.sum_mul, hP.2, one_mul]

lemma attain {n : ℕ} (p ε : ℝ) {P Q : Fin n → ℝ} (hP : P ∈ simplex n) (hQ : Q ∈ simplex n) :
    ∃ π ∈ couplings P Q, Wreg p ε P Q = obj p ε π ∧ IsMinOn (obj p ε) (couplings P Q) π := by
  obtain ⟨π, hπ, hmin⟩ :=
    (coup_compact P hQ).exists_isMinOn (coup_nonempty hP hQ) (obj_cont p ε).continuousOn
  exact ⟨π, hπ, IsLeast.csInf_eq ⟨Set.mem_image_of_mem _ hπ, Set.forall_mem_image.2 hmin⟩, hmin⟩

lemma Wreg_le_iff {n : ℕ} (p ε t : ℝ) {P Q : Fin n → ℝ} (hP : P ∈ simplex n)
    (hQ : Q ∈ simplex n) :
    Wreg p ε P Q ≤ t ↔ ∃ π ∈ couplings P Q, obj p ε π ≤ t := by
  obtain ⟨π, hπ, heq, hmin⟩ := attain p ε hP hQ
  constructor
  · intro h; exact ⟨π, hπ, heq ▸ h⟩
  · rintro ⟨π', hπ', h⟩
    rw [heq]
    exact le_trans (hmin hπ') h

lemma FR_compact {n : ℕ} (p ε t : ℝ) {Q : Fin n → ℝ} (hQ : Q ∈ simplex n) :
    IsCompact {P | P ∈ simplex n ∧ Wreg p ε P Q ≤ t} := by
  let Z : Set ((Fin n → ℝ) × (Fin n → Fin n → ℝ)) :=
    {x | x.1 ∈ simplex n ∧ x.2 ∈ couplings x.1 Q ∧ obj p ε x.2 ≤ t}
  have hZ : {P | P ∈ simplex n ∧ Wreg p ε P Q ≤ t} = Prod.fst '' Z := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, Z]
    constructor
    · rintro ⟨hP, h⟩
      obtain ⟨π, hπ, h'⟩ := (Wreg_le_iff p ε t hP hQ).1 h
      exact ⟨π, hP, hπ, h'⟩
    · rintro ⟨π, hP, hπ, h'⟩
      exact ⟨hP, (Wreg_le_iff p ε t hP hQ).2 ⟨π, hπ, h'⟩⟩
  rw [hZ]
  refine IsCompact.image ?_ continuous_fst
  apply IsCompact.of_isClosed_subset ((isCompact_univ_pi fun _ =>
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).prod
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => (isCompact_Icc (a := (0 : ℝ)) (b := 1))))
  · have : Z = {x : (Fin n → ℝ) × (Fin n → Fin n → ℝ) | ∀ i, 0 ≤ x.1 i} ∩
        {x | ∑ i, x.1 i = 1} ∩ {x | ∀ i j, 0 ≤ x.2 i j} ∩
        {x | ∀ i, ∑ j, x.2 i j = x.1 i} ∩ {x | ∀ j, ∑ i, x.2 i j = Q j} ∩
        {x | obj p ε x.2 ≤ t} := by
      ext x; simp [Z, simplex, couplings, and_assoc]
    rw [this]
    refine ((((IsClosed.inter ?_ ?_).inter ?_).inter ?_).inter ?_).inter ?_
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
    · exact isClosed_eq (by fun_prop) continuous_const
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_le ((obj_cont p ε).comp continuous_snd) continuous_const
  · rintro ⟨P, π⟩ ⟨hP, hπ, -⟩
    simp only [Set.mem_prod, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
    exact ⟨fun i => ⟨hP.1 i, simp_le_one hP i⟩, fun i j => ⟨hπ.1 i j, coup_le_one hQ hπ i j⟩⟩

lemma Wreg_le_W {n : ℕ} (p : ℝ) {ε : ℝ} (hε : 0 ≤ ε) {P Q : Fin n → ℝ} (hP : P ∈ simplex n)
    (hQ : Q ∈ simplex n) : Wreg p ε P Q ≤ W p P Q := by
  obtain ⟨π0, hπ0, heq0, -⟩ := attain p 0 hP hQ
  obtain ⟨π, hπ, heq, hmin⟩ := attain p ε hP hQ
  rw [W_eq, heq0, heq]
  refine le_trans (hmin hπ0) ?_
  rw [obj_split p ε π0]
  have := ent_le hQ hπ0
  nlinarith

lemma W_le_Wreg {n : ℕ} (p : ℝ) {ε : ℝ} (hε : 0 ≤ ε) {P Q : Fin n → ℝ} (hP : P ∈ simplex n)
    (hQ : Q ∈ simplex n) : W p P Q ≤ Wreg p ε P Q + ε * ((n : ℝ) * n) := by
  obtain ⟨π0, hπ0, heq0, hmin0⟩ := attain p 0 hP hQ
  obtain ⟨π, hπ, heq, -⟩ := attain p ε hP hQ
  rw [W_eq, heq0, heq]
  refine le_trans (hmin0 hπ) ?_
  rw [obj_split p ε π]
  have := ent_ge hπ
  nlinarith

end P327780

theorem OMA.solution : type_of% @OMA.S_mo_327780.main := by
  intro n hn p hp c hc Q hQ f hconv hcont
  open P327780 OMA.S_mo_327780 in
  have hfeas : feasible p c Q = {P | P ∈ simplex n ∧ Wreg p 0 P Q ≤ c} := by
    ext P; simp [feasible, W_eq]
  open P327780 OMA.S_mo_327780 in
  refine abstract_main (simplex n) f hcont (fun ε => feasibleReg p ε c Q) (feasible p c Q)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hfeas]; exact FR_compact p 0 c hQ
  · refine ⟨Q, hQ, ?_⟩
    rw [W_eq, Wreg_le_iff p 0 c hQ hQ]
    refine ⟨fun i j => if i = j then Q i else 0, ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩, ?_⟩
    · show 0 ≤ (if i = j then Q i else 0)
      split_ifs
      · exact hQ.1 i
      · exact le_refl 0
    · simp
    · simp
    · have h0 : ∀ i j : Fin n, cost p i j * (if i = j then Q i else 0) = 0 := by
        intro i j
        split_ifs with h
        · subst h
          simp [cost, Real.zero_rpow (by linarith : p ≠ 0)]
        · simp
      simp only [obj, h0, zero_mul, add_zero, Finset.sum_const_zero]
      exact hc.le
  · intro ε _ P hP; exact hP.1
  · intro P hP; exact hP.1
  · intro ε hε P hP
    exact ⟨hP.1, le_trans (Wreg_le_W p hε.le hP.1 hQ) hP.2⟩
  · intro ε _
    exact FR_compact p ε c hQ
  · intro U hU hsubU
    let V : ℕ → Set (Fin n → ℝ) :=
      fun k => {P | P ∈ simplex n ∧ Wreg p 0 P Q ≤ c + 1 / ((k : ℝ) + 1)}
    have hanti : Antitone V := by
      intro k l hkl P hP
      refine ⟨hP.1, le_trans hP.2 ?_⟩
      gcongr
    obtain ⟨k, hk⟩ := exists_subset_nhds_of_isCompact (V := V) hanti.directed_ge
      (fun k => FR_compact p 0 _ hQ) (U := U) (by
        intro x hx
        apply hU.mem_nhds
        apply hsubU
        rw [Set.mem_iInter] at hx
        refine ⟨(hx 0).1, ?_⟩
        rw [W_eq]
        apply le_of_forall_pos_le_add
        intro δ hδ
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
        exact le_trans (hx m).2 (by linarith))
    have hδ : (0 : ℝ) < 1 / (((k : ℝ) + 1) * ((n : ℝ) * n + 1)) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    intro P hP
    apply hk
    refine ⟨hP.1, ?_⟩
    rw [← W_eq]
    have h1 := W_le_Wreg p hε.1.le hP.1 hQ
    have h2 := hP.2
    have h3 : ε * ((n : ℝ) * n) ≤ 1 / ((k : ℝ) + 1) := by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hn1 : (0 : ℝ) ≤ (n : ℝ) * n := by positivity
      have := hε.2
      rw [lt_div_iff₀ (by positivity)] at this
      rw [le_div_iff₀ hk1]
      nlinarith
    show W p P Q ≤ c + 1 / ((k : ℝ) + 1)
    linarith
