import OMAStatements.S_mo_385441
open OMA.S_mo_385441
open Set Metric MeasureTheory

namespace OMA

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma scaleBall {n : ℕ} [Nonempty (Fin n)] (x y : Euc n)
    {k r : ℝ} (hk : 0 ≤ k) :
    volume (ball x (k * r)) = ENNReal.ofReal (k ^ n) * volume (ball y r) := by
  rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball,
    ENNReal.ofReal_mul hk, mul_pow, ← ENNReal.ofReal_pow hk, mul_assoc]
  simp

private lemma finitePacking {X : Type*} [PseudoMetricSpace X] {s : ℝ} (hs : 0 < s)
    (f : Finset X) :
    ∃ g : Finset X, g ⊆ f ∧ (↑g : Set X).Pairwise (fun y z => 2 * s ≤ dist y z) ∧
      ∀ y ∈ f, ∃ z ∈ g, dist y z < 2 * s := by
  classical
  induction f using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | @insert y f hy ih =>
    obtain ⟨g, hgf, hd, hc⟩ := ih
    by_cases h : ∃ z ∈ g, dist y z < 2 * s
    · refine ⟨g, hgf.trans (Finset.subset_insert _ _), hd, ?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact h
      · exact hc w hw
    · push Not at h
      refine ⟨insert y g, Finset.insert_subset_insert _ hgf, ?_, ?_⟩
      · intro w hw z hz hwz
        have hw' : w ∈ insert y g := hw
        have hz' : z ∈ insert y g := hz
        rcases Finset.mem_insert.mp hw' with rfl | hwg
        · rcases Finset.mem_insert.mp hz' with rfl | hzg
          · exact (hwz rfl).elim
          · exact h z hzg
        · rcases Finset.mem_insert.mp hz' with rfl | hzg
          · rw [dist_comm]
            exact h w hwg
          · exact hd hwg hzg hwz
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact ⟨w, Finset.mem_insert_self _ _, by simpa using hs⟩
        · obtain ⟨z, hz, hdist⟩ := hc w hw
          exact ⟨z, Finset.mem_insert_of_mem hz, hdist⟩

private lemma compactPacking {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : IsCompact A) {s : ℝ} (hs : 0 < s) :
    ∃ g : Finset A, (↑g : Set A).PairwiseDisjoint (fun y => ball (y : X) s) ∧
      thickening s A ⊆ ⋃ y ∈ g, ball (y : X) (4 * s) := by
  classical
  obtain ⟨f, hf⟩ := hA.elim_finite_subcover (fun y : A => ball (y : X) s)
    (fun _ => isOpen_ball) (by
      intro y hy
      exact mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self hs⟩)
  obtain ⟨g, _, hgd, hgc⟩ := finitePacking hs f
  refine ⟨g, ?_, ?_⟩
  · intro y hy z hz hyz
    apply ball_disjoint_ball
    have hh := hgd hy hz hyz
    change 2 * s ≤ dist (y : X) (z : X) at hh
    linarith
  · intro w hw
    obtain ⟨y, hy, hwy⟩ := mem_thickening_iff.mp hw
    obtain ⟨v, hv⟩ := mem_iUnion.mp (hf hy)
    obtain ⟨hvf, hyv⟩ := mem_iUnion.mp hv
    obtain ⟨z, hz, hvz⟩ := hgc v hvf
    refine mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hz, ?_⟩⟩
    rw [mem_ball] at hyv ⊢
    change dist (v : X) (z : X) < 2 * s at hvz
    linarith [dist_triangle w y (z : X), dist_triangle y (v : X) (z : X)]

private lemma frontierNear {n : ℕ} {D : Set (Euc n)} (hD : IsOpen D)
    {y : Euc n} (hy : y ∉ D) {s : ℝ} (hs : 0 < s)
    (hi : (ball y s ∩ D).Nonempty) : (ball y s ∩ frontier D).Nonempty := by
  by_contra h
  have hc : ball y s ⊆ D ∪ (closure D)ᶜ := by
    intro w hw
    by_cases hd : w ∈ closure D
    · left
      by_contra hn
      exact h ⟨w, hw, hd, by simpa [hD.interior_eq] using hn⟩
    · exact Or.inr hd
  have hd : Disjoint D (closure D)ᶜ := by
    rw [Set.disjoint_left]
    exact fun w hw hn => hn (subset_closure hw)
  exact hy ((isConnected_ball hs).isPreconnected.subset_left_of_subset_union
    hD isClosed_closure.isOpen_compl hd hc hi (mem_ball_self hs))

private lemma shrinkVolume {n : ℕ} [Nonempty (Fin n)]
    {A : Set (Euc n)} (hA : IsCompact A) {s b : ℝ} (hs : 0 < s) (hb : 0 < b)
    (hb1 : b ≤ 1) (hfin : volume (thickening s A) ≠ ⊤)
    (hh : ∀ y ∈ A, ∃ z, ball z (b * s) ⊆ ball y s \ A) :
    (volume (thickening ((b / 2) * s) A)).toReal ≤
      (1 - (b / 8) ^ n) * (volume (thickening s A)).toReal := by
  classical
  obtain ⟨g, hg, hcover⟩ := compactPacking hA hs
  choose z hz using fun y : A => hh y y.property
  let H : A → Set (Euc n) := fun y => ball (z y) ((b / 2) * s)
  let U := ⋃ y ∈ g, H y
  let T := thickening ((b / 2) * s) A
  let S := thickening s A
  have hsmall : (b / 2) * s ≤ b * s :=
    mul_le_mul_of_nonneg_right (by linarith) hs.le
  have hH (y : A) : H y ⊆ ball (y : Euc n) s \ A :=
    (ball_subset_ball hsmall).trans (hz y)
  have hU : U ⊆ S := by
    intro w hw
    obtain ⟨y, hy⟩ := mem_iUnion.mp hw
    obtain ⟨_, hw⟩ := mem_iUnion.mp hy
    exact mem_thickening_iff.mpr ⟨y, y.property, (hH y hw).1⟩
  have hT : T ⊆ S :=
    thickening_mono (by nlinarith) A
  have hd : Disjoint U T := by
    rw [Set.disjoint_left]
    intro w hw ht
    obtain ⟨y, hy⟩ := mem_iUnion.mp hw
    obtain ⟨_, hw⟩ := mem_iUnion.mp hy
    obtain ⟨v, hv, hwv⟩ := mem_thickening_iff.mp ht
    have hwz : dist w (z y) < (b / 2) * s := hw
    have hvz : v ∈ ball (z y) (b * s) := by
      rw [mem_ball]
      linarith [dist_triangle v w (z y), dist_comm v w]
    exact (hz y hvz).2 hv
  have hsum : volume U = ∑ y ∈ g, volume (H y) := by
    apply measure_biUnion_finset
    · intro y hy w hw hyw
      exact (hg hy hw hyw).mono (fun _ hx => (hH y hx).1) (fun _ hx => (hH w hx).1)
    · exact fun _ _ => isOpen_ball.measurableSet
  have hscaled (y : A) : volume (H y) =
      ENNReal.ofReal ((b / 8) ^ n) * volume (ball (y : Euc n) (4 * s)) := by
    change volume (ball (z y) ((b / 2) * s)) = _
    rw [show (b / 2) * s = (b / 8) * (4 * s) by ring]
    exact scaleBall _ _ (by positivity)
  have hlo : ENNReal.ofReal ((b / 8) ^ n) * volume S ≤ volume U := by
    rw [hsum]
    simp_rw [hscaled, ← Finset.mul_sum]
    gcongr
    exact (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
  have hUfin : volume U ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hU)
  have hTfin : volume T ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hT)
  have hadd : volume U + volume T ≤ volume S := by
    rw [← measure_union hd isOpen_thickening.measurableSet]
    exact measure_mono (union_subset hU hT)
  have h₁ := ENNReal.toReal_mono hUfin hlo
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h₁
  have h₂ := ENNReal.toReal_mono hfin hadd
  rw [ENNReal.toReal_add hUfin hTfin] at h₂
  change (volume T).toReal ≤ (1 - (b / 8) ^ n) * (volume S).toReal
  linarith

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_385441.main := by
  intro n D hD hI
  cases n with
  | zero =>
    have hF : frontier D = ∅ := by
      by_cases h : D.Nonempty
      · rw [h.eq_univ, frontier_univ]
      · rw [Set.not_nonempty_iff_eq_empty.mp h, frontier_empty]
    constructor <;> intro _ <;> refine ⟨1, 1, by norm_num, by norm_num, ?_⟩ <;>
      intro x hx <;> rw [hF] at hx <;> exact hx.elim
  | succ n =>
    constructor
    · rintro ⟨a, R, ha, hR, h⟩
      refine ⟨a ^ (n + 1), R, by positivity, hR, ?_⟩
      intro x hx r hr hrR
      obtain ⟨y, hy⟩ := h x hx r hr hrR
      rw [← scaleBall y x ha.le]
      exact measure_mono hy
    · rintro ⟨c, R', hc, hR', hden⟩
      obtain ⟨a, R, ha, hR, hint⟩ := hI
      let b : ℝ := min a 1 / 2
      let t : ℝ := b / 2
      let q : ℝ := (b / 8) ^ (n + 1)
      have hb : 0 < b := div_pos (lt_min ha zero_lt_one) (by norm_num)
      have hb1 : b ≤ 1 := by
        dsimp [b]
        linarith [min_le_right a (1 : ℝ)]
      have ht : 0 < t := by dsimp [t]; positivity
      have ht1 : t ≤ 1 := by dsimp [t]; linarith
      have hq : 0 < q := by dsimp [q]; positivity
      have hq1 : q ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
        (show 0 < c * (1 / 2 : ℝ) ^ (n + 1) by positivity)
        (show 1 - q < 1 by linarith)
      refine ⟨t ^ N / 4, min R R', by positivity, lt_min hR hR', ?_⟩
      intro x hx r hr hrR
      let A : Set (Euc (n + 1)) := closedBall x (r / 2) ∩ Dᶜ
      let s : ℕ → ℝ := fun k => r / 2 * t ^ k
      let δ : ℝ := t ^ N / 4 * r
      have hA : IsCompact A :=
        (isCompact_closedBall _ _).inter_right hD.isClosed_compl
      have hs (k : ℕ) : 0 < s k := by dsimp [s]; positivity
      have hsr (k : ℕ) : s k ≤ r / 2 :=
        mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.le ht1)
      have hsδ (k : ℕ) (hk : k ≤ N) : δ ≤ s k / 2 := by
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
        have hpow : t ^ N ≤ t ^ k := by
          rw [hj, pow_add]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.le ht1)
        dsimp [δ, s]
        nlinarith [mul_le_mul_of_nonneg_right hpow hr.le]
      have hδr : δ ≤ r / 4 := by
        dsimp [δ]
        nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ (n := N) ht.le ht1) hr.le]
      have hcontain (k : ℕ) : thickening (s k) A ⊆ ball x r := by
        intro w hw
        obtain ⟨y, hy, hwy⟩ := mem_thickening_iff.mp hw
        have hyx : dist y x ≤ r / 2 := hy.1
        exact mem_ball.mpr (by linarith [dist_triangle w y x, hsr k])
      have hfin (k : ℕ) : volume (thickening (s k) A) ≠ ⊤ :=
        ne_top_of_le_ne_top measure_ball_ne_top (measure_mono (hcontain k))
      by_contra hn
      have hinter (y : Euc (n + 1)) (hy : y ∈ A) :
          (ball y δ ∩ D).Nonempty := by
        by_contra h
        apply hn
        refine ⟨y, ?_⟩
        intro w hw
        have hyx : dist y x ≤ r / 2 := hy.1
        have hwy : dist w y < δ := hw
        exact ⟨mem_ball.mpr (by linarith [dist_triangle w y x]), fun hwD => h ⟨w, hw, hwD⟩⟩
      have hholes (k : ℕ) (hk : k ≤ N) (y : Euc (n + 1)) (hy : y ∈ A) :
          ∃ z, ball z (b * s k) ⊆ ball y (s k) \ A := by
        have hi : (ball y (s k / 2) ∩ D).Nonempty :=
          (hinter y hy).mono (inter_subset_inter_left _ (ball_subset_ball (hsδ k hk)))
        obtain ⟨w, hw, hwF⟩ := frontierNear hD hy.2 (by positivity) hi
        have hcut : s k / 2 ≤ R := by
          have hrR' := (le_min_iff.mp hrR).1
          linarith [hsr k]
        obtain ⟨z, hz⟩ := hint w hwF (s k / 2) (by positivity) hcut
        refine ⟨z, ?_⟩
        intro v hv
        have hbr : b * s k ≤ a * (s k / 2) := by
          dsimp [b]
          nlinarith [mul_le_mul_of_nonneg_right (min_le_left a 1) (hs k).le]
        obtain ⟨hvw, hvD⟩ := hz (ball_subset_ball hbr hv)
        have hvw' : dist v w < s k / 2 := hvw
        have hwy : dist w y < s k / 2 := hw
        exact ⟨mem_ball.mpr (by linarith [dist_triangle v w y]), fun hvA => hvA.2 hvD⟩
      let V : ℕ → ℝ := fun k => (volume (thickening (s k) A)).toReal
      let M : ℝ := (volume (ball x r)).toReal
      have hM : 0 < M := ENNReal.toReal_pos
        (isOpen_ball.measure_pos volume ⟨x, mem_ball_self hr⟩).ne' measure_ball_ne_top
      have hstep (k : ℕ) (hk : k ≤ N) : V (k + 1) ≤ (1 - q) * V k := by
        have he : s (k + 1) = (b / 2) * s k := by
          dsimp [s]
          rw [pow_succ]
          change r / 2 * (t ^ k * t) = t * (r / 2 * t ^ k)
          ring
        dsimp [V]
        rw [he]
        exact shrinkVolume hA (hs k) hb hb1 (hfin k) (hholes k hk)
      have hiter (k : ℕ) (hk : k ≤ N) : V k ≤ (1 - q) ^ k * M := by
        induction k with
        | zero =>
          simpa using ENNReal.toReal_mono measure_ball_ne_top (measure_mono (hcontain 0))
        | succ k ih =>
          have hk' : k ≤ N := by omega
          calc
            V (k + 1) ≤ (1 - q) * V k := hstep k hk'
            _ ≤ (1 - q) * ((1 - q) ^ k * M) :=
              mul_le_mul_of_nonneg_left (ih hk') (sub_nonneg.mpr hq1)
            _ = (1 - q) ^ (k + 1) * M := by rw [pow_succ]; ring
      have hsub : ball x (r / 2) \ D ⊆ thickening (s N) A := by
        intro y hy
        exact mem_thickening_iff.mpr ⟨y, ⟨ball_subset_closedBall hy.1, hy.2⟩, by simpa using hs N⟩
      have hlow := (hden x hx (r / 2) (by positivity)
        (by linarith [(le_min_iff.mp hrR).2])).trans (measure_mono hsub)
      have hlow' := ENNReal.toReal_mono (hfin N) hlow
      rw [show r / 2 = (1 / 2 : ℝ) * r by ring,
        scaleBall x x (by norm_num), ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofReal (by positivity)] at hlow'
      have hlt := mul_lt_mul_of_pos_right hN hM
      have hup := hiter N le_rfl
      change c * ((1 / 2 : ℝ) ^ (n + 1) * M) ≤ V N at hlow'
      nlinarith
