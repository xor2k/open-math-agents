import OMAStatements.S_mo_326830

open OMA.S_mo_326830

namespace OMA.Mo326830

lemma step_pos {a b : ℝ} (P : Partition a b) (i : Fin P.n) : 0 < P.step i := by
  apply sub_pos.mpr
  apply P.strictMono
  exact (Fin.castSucc_lt_succ (i := i))

lemma telescope (n : ℕ) (g : Fin (n+1) → ℝ) :
    (∑ i : Fin n, (g i.succ - g i.castSucc)) = g (Fin.last n) - g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have H := ih (fun i => g i.castSucc)
    change (∑ i : Fin n, (g i.succ.castSucc - g i.castSucc.castSucc)) =
      g (Fin.last n).castSucc - g 0 at H
    change (∑ i : Fin n, (g i.castSucc.succ - g i.castSucc.castSucc)) +
      (g (Fin.last (n+1)) - g (Fin.last n).castSucc) = _
    have he (i : Fin n) : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
    simp only [he]
    rw [H]
    ring

lemma sum_step {a b : ℝ} (P : Partition a b) : ∑ i, P.step i = b - a := by
  simpa only [Partition.step, P.left_eq, P.right_eq] using (telescope P.n P.pts)

lemma point_mem {a b : ℝ} (P : Partition a b) (i : Fin (P.n+1)) :
    P.pts i ∈ Set.Icc a b := by
  constructor
  · simpa only [P.left_eq] using P.strictMono.monotone (Fin.zero_le i)
  · simpa only [P.right_eq] using P.strictMono.monotone (Fin.le_last i)

lemma theta_mem {a b : ℝ} (P : Partition a b) (θ : ℝ → ℝ)
    (H : ∀ x ∈ Set.Ioc 0 (b-a), θ x ∈ Set.Icc 0 1) (i : Fin P.n) :
    P.pts i.castSucc ≤ P.pts i.castSucc + θ (P.step i) * P.step i ∧
    P.pts i.castSucc + θ (P.step i) * P.step i ≤ P.pts i.succ := by
  have hp := step_pos P i
  have hs : P.step i ≤ b-a := by
    have hu := (point_mem P i.succ).2
    have hl := (point_mem P i.castSucc).1
    unfold Partition.step
    linarith
  have ht := H _ ⟨hp, hs⟩
  have h₀ := mul_nonneg ht.1 hp.le
  have h₁ := mul_le_of_le_one_left hp.le ht.2
  unfold Partition.step at *
  constructor <;> linarith

lemma weight_le {a b : ℝ} (P : Partition a b) (s : Finset (Fin P.n))
    (u v : ℝ) (huv : u ≤ v)
    (H : ∀ i ∈ s, u ≤ P.pts i.castSucc ∧ P.pts i.succ ≤ v) :
    (∑ i ∈ s, P.step i) ≤ v-u := by
  let c : ℝ → ℝ := fun x => max u (min v x)
  have hc : Monotone c := fun x y h => max_le_max le_rfl (min_le_min le_rfl h)
  have he (x : ℝ) (hx : u ≤ x) (hy : x ≤ v) : c x = x := by
    exact (congrArg (max u) (min_eq_right hy)).trans (max_eq_right hx)
  let w : Fin P.n → ℝ := fun i => c (P.pts i.succ) - c (P.pts i.castSucc)
  calc
    (∑ i ∈ s, P.step i) = ∑ i ∈ s, w i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hh := H i hi
      have hm := P.strictMono.monotone ((Fin.castSucc_lt_succ (i := i))).le
      dsimp [w, Partition.step]
      rw [he _ (hh.1.trans hm) hh.2, he _ hh.1 (hm.trans hh.2)]
    _ ≤ ∑ i, w i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      intro i _ _
      exact sub_nonneg.mpr (hc (P.strictMono.monotone ((Fin.castSucc_lt_succ (i := i))).le))
    _ = c b - c a := by
      simpa only [w, Function.comp_apply, P.left_eq, P.right_eq] using
        telescope P.n (c ∘ P.pts)
    _ ≤ v-u := by
      have h₁ : c b ≤ v := max_le huv (min_le_left _ _)
      have h₂ : u ≤ c a := le_max_left _ _
      linarith

def ap (a b h : ℝ) (N : ℕ) (s : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then a else if j = 2*N+1 then b
  else if j % 2 = 1 then s (j/2) else s ((j-1)/2)+h

lemma ap_zero (a b h : ℝ) (N : ℕ) (s : ℕ → ℝ) : ap a b h N s 0 = a := by
  simp [ap]

lemma ap_end (a b h : ℝ) (N : ℕ) (s : ℕ → ℝ) :
    ap a b h N s (2*N+1) = b := by
  simp [ap]

lemma ap_odd (a b h : ℝ) (N : ℕ) (s : ℕ → ℝ) (j : ℕ) (hj : j < N) :
    ap a b h N s (2*j+1) = s j := by
  simp [ap, hj.ne, show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega]

lemma ap_even (a b h : ℝ) (N : ℕ) (s : ℕ → ℝ) (j : ℕ) (_hj : j < N) :
    ap a b h N s (2*j+2) = s j+h := by
  simp [ap, show 2*j+2 ≠ 2*N+1 by omega, show (2*j+1)/2=j by omega]

lemma ap_step {a b h D : ℝ} {N : ℕ} (hN : 0 < N) (s : ℕ → ℝ)
    (hl : 0 < s 0-a ∧ s 0-a < D)
    (hr : 0 < b-(s (N-1)+h) ∧ b-(s (N-1)+h) < D)
    (hh : 0 < h ∧ h < D)
    (hg : ∀ j, j+1 < N → 0 < s (j+1)-(s j+h) ∧ s (j+1)-(s j+h) < D)
    (j : ℕ) (hj : j < 2*N+1) :
    0 < ap a b h N s (j+1) - ap a b h N s j ∧
    ap a b h N s (j+1) - ap a b h N s j < D := by
  by_cases hz : j = 0
  · subst j
    rw [ap_zero, show (0:ℕ)+1=2*0+1 by omega, ap_odd _ _ _ _ _ _ hN]
    exact hl
  by_cases he : j = 2*N
  · subst j
    rw [ap_end, show 2*N=2*(N-1)+2 by omega, ap_even _ _ _ _ _ _ (by omega)]
    exact hr
  by_cases ho : j % 2 = 1
  · obtain ⟨k, rfl⟩ : ∃ k, j = 2*k+1 := ⟨j/2, by omega⟩
    rw [show 2*k+1+1=2*k+2 by omega, ap_odd _ _ _ _ _ _ (by omega),
      ap_even _ _ _ _ _ _ (by omega), add_sub_cancel_left]
    exact hh
  · obtain ⟨k, rfl⟩ : ∃ k, j = 2*k+2 := ⟨(j-1)/2, by omega⟩
    rw [show 2*k+2+1=2*(k+1)+1 by omega, ap_even _ _ _ _ _ _ (by omega),
      ap_odd _ _ _ _ _ _ (by omega)]
    exact hg k (by omega)

def apPartition {a b h D : ℝ} {N : ℕ} (hN : 0 < N) (s : ℕ → ℝ)
    (hl : 0 < s 0-a ∧ s 0-a < D)
    (hr : 0 < b-(s (N-1)+h) ∧ b-(s (N-1)+h) < D)
    (hh : 0 < h ∧ h < D)
    (hg : ∀ j, j+1 < N → 0 < s (j+1)-(s j+h) ∧ s (j+1)-(s j+h) < D) :
    Partition a b where
  n := 2*N+1
  n_pos := by omega
  pts j := ap a b h N s j.val
  strictMono := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact sub_pos.mp (ap_step hN s hl hr hh hg i.val i.isLt).1
  left_eq := ap_zero _ _ _ _ _
  right_eq := ap_end _ _ _ _ _

lemma ap_mesh {a b h D : ℝ} {N : ℕ} (hN : 0 < N) (s : ℕ → ℝ)
    (hl : 0 < s 0-a ∧ s 0-a < D)
    (hr : 0 < b-(s (N-1)+h) ∧ b-(s (N-1)+h) < D)
    (hh : 0 < h ∧ h < D)
    (hg : ∀ j, j+1 < N → 0 < s (j+1)-(s j+h) ∧ s (j+1)-(s j+h) < D) :
    (apPartition hN s hl hr hh hg).mesh < D := by
  apply (Finset.sup'_lt_iff _).mpr
  intro i _
  exact (ap_step hN s hl hr hh hg i.val i.isLt).2

lemma ap_sum {a b h D M A η : ℝ} {N : ℕ} (hN : 0 < N) (s : ℕ → ℝ)
    (hl : 0 < s 0-a ∧ s 0-a < D)
    (hr : 0 < b-(s (N-1)+h) ∧ b-(s (N-1)+h) < D)
    (hh : 0 < h ∧ h < D)
    (hg : ∀ j, j+1 < N → 0 < s (j+1)-(s j+h) ∧ s (j+1)-(s j+h) < D)
    (f θ : ℝ → ℝ) (HM : ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (HT : ∀ x ∈ Set.Ioc 0 (b-a), θ x ∈ Set.Icc 0 1)
    (HA : ∀ P : Partition a b, P.mesh < D → |thetaRiemannSum f θ P - A| < η) :
    |(∑ j : Fin N, f (s j.val + θ h*h)*h) - A| <
      η + M*(b-a-(N:ℝ)*h) := by
  classical
  let P := apPartition hN s hl hr hh hg
  let e : Fin N ↪ Fin P.n :=
    ⟨fun j => ⟨2*j.val+1, by change 2*j.val+1 < 2*N+1; omega⟩,
      by intro i j hij; have H := congrArg Fin.val hij; apply Fin.ext; dsimp at H; omega⟩
  let B := Finset.univ.map e
  let g : Fin P.n → ℝ := fun i =>
    f (P.pts i.castSucc + θ (P.step i)*P.step i)*P.step i
  have hp (j : Fin N) : P.pts (e j).castSucc = s j.val :=
    ap_odd a b h N s j.val j.isLt
  have hs (j : Fin N) : P.step (e j) = h := by
    change ap a b h N s (2*j.val+2) - P.pts (e j).castSucc = h
    rw [hp, ap_even a b h N s j.val j.isLt, add_sub_cancel_left]
  have hB : (∑ i ∈ B, P.step i) = (N:ℝ)*h := by
    simp [B, Finset.sum_map, hs, nsmul_eq_mul]
  have hG : (∑ i ∈ B, g i) = ∑ j : Fin N, f (s j.val + θ h*h)*h := by
    simp [B, Finset.sum_map, g, hp, hs]
  have hR : (∑ i ∈ Finset.univ \ B, P.step i) = b-a-(N:ℝ)*h := by
    have H := Finset.sum_sdiff (f := P.step) (Finset.subset_univ B)
    rw [hB, sum_step] at H
    linarith
  have hbound : |∑ i ∈ Finset.univ \ B, g i| ≤ M*(b-a-(N:ℝ)*h) := by
    calc
      _ ≤ ∑ i ∈ Finset.univ \ B, |g i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.univ \ B, M * P.step i := by
        apply Finset.sum_le_sum
        intro i _
        have T := theta_mem P θ HT i
        rw [show |g i| = |f (P.pts i.castSucc + θ (P.step i)*P.step i)| * P.step i by
          simp [g, abs_mul, abs_of_pos (step_pos P i)]]
        exact mul_le_mul_of_nonneg_right
          (HM _ ⟨(point_mem P i.castSucc).1.trans T.1, T.2.trans (point_mem P i.succ).2⟩)
          (step_pos P i).le
      _ = _ := by rw [← Finset.mul_sum, hR]
  have hA := HA P (ap_mesh hN s hl hr hh hg)
  change |(∑ i, g i) - A| < η at hA
  have hsplit := Finset.sum_sdiff (f := g) (Finset.subset_univ B)
  rw [hG] at hsplit
  rw [← hsplit] at hA
  have h₁ := (abs_lt.mp hA).1
  have h₂ := (abs_lt.mp hA).2
  have h₃ := (abs_le.mp hbound).1
  have h₄ := (abs_le.mp hbound).2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

def base (a L r : ℝ) (k j : ℕ) : ℝ := a + ((j:ℝ)+1)*L + (k:ℝ)*r

lemma grid_sum {a b L r D M A η : ℝ} {N k : ℕ}
    (hN : 0 < N) (hb : b = a + ((N:ℝ)+2)*L)
    (hr : 0 < r) (hL : 6*r ≤ L) (hk : (k:ℝ)*r ≤ L-r) (hD : 3*L < D)
    (f θ : ℝ → ℝ) (HM : ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (HT : ∀ x ∈ Set.Ioc 0 (b-a), θ x ∈ Set.Icc 0 1)
    (HA : ∀ P : Partition a b, P.mesh < D → |thetaRiemannSum f θ P - A| < η)
    (w : Fin N → ℝ)
    (hw : ∀ j, w j ∈ Set.Icc (base a L r k j.val) (base a L r k j.val+2*r)) :
    |(∑ j : Fin N, f (w j)*(L-3*r)) - A| <
      η + M*(b-a-(N:ℝ)*(L-3*r)) := by
  let h := L-3*r
  have hh : 0 < h := by dsimp [h]; linarith
  have hhb : h < D := by dsimp [h]; linarith
  have hNL : 0 ≤ (N:ℝ)*L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have ht := HT h ⟨hh, by dsimp [h]; rw [hb]; linarith⟩
  let q := θ h*h
  have hq : 0 ≤ q := mul_nonneg ht.1 hh.le
  have hqh : q ≤ h := mul_le_of_le_one_left hh.le ht.2
  let s (j : ℕ) : ℝ := if hj : j < N then w ⟨j,hj⟩ - q else 0
  have sk (j : ℕ) (hj : j < N) :
      base a L r k j ≤ s j+q ∧ s j+q ≤ base a L r k j+2*r := by
    simpa [s, hj] using hw ⟨j,hj⟩
  have hkr : 0 ≤ (k:ℝ)*r := mul_nonneg (Nat.cast_nonneg _) hr.le
  have hl : 0 < s 0-a ∧ s 0-a < D := by
    obtain ⟨h₁,h₂⟩ := sk 0 hN
    simp [base] at h₁ h₂
    dsimp [h] at hqh
    constructor <;> linarith
  have hright : 0 < b-(s (N-1)+h) ∧ b-(s (N-1)+h) < D := by
    obtain ⟨h₁,h₂⟩ := sk (N-1) (by omega)
    have hcast : ((N-1:ℕ):ℝ)+1 = (N:ℝ) := by
      exact_mod_cast (show N-1+1 = N by omega)
    simp only [base, hcast] at h₁ h₂
    dsimp [h] at *
    rw [hb]
    constructor <;> linarith
  have hg (j : ℕ) (hj : j+1 < N) :
      0 < s (j+1)-(s j+h) ∧ s (j+1)-(s j+h) < D := by
    obtain ⟨h₁,h₂⟩ := sk j (by omega)
    obtain ⟨h₃,h₄⟩ := sk (j+1) hj
    simp only [base, Nat.cast_add, Nat.cast_one, add_mul] at h₁ h₂ h₃ h₄
    dsimp [h]
    constructor <;> linarith
  have H := ap_sum hN s hl hright ⟨hh,hhb⟩ hg f θ HM HT HA
  simpa [s, q, h] using H

lemma exists_cell (x r : ℝ) (_hr : 0 < r) (n : ℕ)
    (hx : 0 ≤ x) (hb : x < (n:ℝ)*r) :
    ∃ j : Fin n, (j.val:ℝ)*r ≤ x ∧ x < ((j.val:ℝ)+1)*r := by
  induction n with
  | zero => simp at hb; linarith
  | succ n ih =>
    by_cases H : x < (n:ℝ)*r
    · obtain ⟨j,hj⟩ := ih H
      exact ⟨j.castSucc,hj⟩
    · refine ⟨Fin.last n, le_of_not_gt H, ?_⟩
      simpa using hb

lemma cover_sum {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (U V : Finset ι) (S : κ → μ → Finset ι)
    (hc : ∀ i, i ∈ U ∨ i ∈ V ∨ ∃ k j, i ∈ S k j) :
    (∑ i, w i) ≤ (∑ i ∈ U, w i) + (∑ i ∈ V, w i) + ∑ k, ∑ j, ∑ i ∈ S k j, w i := by
  classical
  let W (T : Finset ι) (i : ι) := if i ∈ T then w i else 0
  have hn (T : Finset ι) (i : ι) : 0 ≤ W T i := by
    dsimp [W]
    split <;> simp [hw]
  have hh (i : ι) : w i ≤ W U i + W V i + ∑ k, ∑ j, W (S k j) i := by
    have H₁ := hn U i
    have H₂ := hn V i
    have H₃ : 0 ≤ ∑ k, ∑ j, W (S k j) i :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => hn _ _
    rcases hc i with H | H | ⟨k,j,H⟩
    · have he : W U i = w i := if_pos H
      linarith
    · have he : W V i = w i := if_pos H
      linarith
    · have he : W (S k j) i = w i := if_pos H
      have hj : W (S k j) i ≤ ∑ j', W (S k j') i :=
        Finset.single_le_sum (fun j' _ => hn _ _) (Finset.mem_univ j)
      have hk : (∑ j', W (S k j') i) ≤ ∑ k', ∑ j', W (S k' j') i :=
        Finset.single_le_sum (fun k' _ => Finset.sum_nonneg fun j' _ => hn _ _)
          (Finset.mem_univ k)
      linarith
  calc
    _ ≤ ∑ i, (W U i + W V i + ∑ k, ∑ j, W (S k j) i) :=
      Finset.sum_le_sum fun i _ => hh i
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset κ))]
      congr 1
      · congr 1 <;> simp [W]
      · apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        simp [W]

lemma weighted_bound {a b : ℝ} (P : Partition a b) (d : Fin P.n → ℝ)
    (S : Finset (Fin P.n)) (u v C : ℝ) (huv : u ≤ v) (hC : 0 ≤ C)
    (hs : ∀ i ∈ S, u ≤ P.pts i.castSucc ∧ P.pts i.succ ≤ v)
    (hd : ∀ i ∈ S, d i ≤ C) :
    (∑ i ∈ S, d i * P.step i) ≤ C*(v-u) := by
  calc
    _ ≤ ∑ i ∈ S, C * P.step i :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hd i hi) (step_pos P i).le
    _ = C*(∑ i ∈ S, P.step i) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (weight_le P S u v huv hs) hC

lemma pick {ι : Type*} (S : Finset ι) (t v : ι → ℝ) (f : ℝ → ℝ) (u r : ℝ)
    (hr : 0 ≤ r)
    (H : ∀ i ∈ S, t i ∈ Set.Icc u (u+2*r) ∧ v i ∈ Set.Icc u (u+2*r)) :
    ∃ x y : ℝ, x ∈ Set.Icc u (u+2*r) ∧ y ∈ Set.Icc u (u+2*r) ∧
      0 ≤ f x-f y ∧ ∀ i ∈ S, |f (t i)-f (v i)| ≤ f x-f y := by
  classical
  by_cases h : S.Nonempty
  · obtain ⟨i,hi,hm⟩ := Finset.exists_max_image S (fun i => |f (t i)-f (v i)|) h
    obtain ⟨ht,hv⟩ := H i hi
    by_cases he : f (v i) ≤ f (t i)
    · refine ⟨t i,v i,ht,hv,sub_nonneg.mpr he,?_⟩
      simpa [abs_of_nonneg (sub_nonneg.mpr he)] using hm
    · have he' : f (t i) - f (v i) ≤ 0 := sub_nonpos.mpr (le_of_not_ge he)
      refine ⟨v i,t i,hv,ht,by linarith,?_⟩
      intro j hj
      have H' := hm j hj
      rw [abs_of_nonpos he'] at H'
      linarith
  · refine ⟨u,u,⟨le_rfl,by linarith⟩,⟨le_rfl,by linarith⟩,by simp,?_⟩
    intro i hi
    exact (h ⟨i,hi⟩).elim

lemma estimate {a b L r D M A η : ℝ} {N K : ℕ}
    (hN : 0 < N) (hb : b = a + ((N:ℝ)+2)*L)
    (hr : 0 < r) (hL : 6*r ≤ L) (hK : (K:ℝ)*r = L) (hD : 3*L < D)
    (hM : 0 ≤ M) (hη : 0 < η)
    (f θ : ℝ → ℝ) (HM : ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (HT : ∀ x ∈ Set.Ioc 0 (b-a), θ x ∈ Set.Icc 0 1)
    (HA : ∀ P : Partition a b, P.mesh < D → |thetaRiemannSum f θ P - A| < η)
    (P : Partition a b) (hP : P.mesh < r) (t : Fin P.n → ℝ)
    (ht : ∀ i, P.pts i.castSucc ≤ t i ∧ t i ≤ P.pts i.succ) :
    |taggedRiemannSum f P t - thetaRiemannSum f θ P| ≤
      6*M*L + 8*(η + M*(b-a-(N:ℝ)*(L-3*r))) := by
  classical
  let h := L-3*r
  let E := 2*(η+M*(b-a-(N:ℝ)*h))
  have hLp : 0 < L := by linarith
  have hh : 0 < h := by dsimp [h]; linarith
  have hhalf : L ≤ 2*h := by dsimp [h]; linarith
  have hrem : 0 ≤ b-a-(N:ℝ)*h := by
    have H := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hr.le
    rw [hb]
    dsimp [h]
    linarith
  have hE : 0 ≤ E := by
    dsimp [E]
    linarith [mul_nonneg hM hrem]
  let x (i : Fin P.n) := P.pts i.castSucc
  let y (i : Fin P.n) := P.pts i.succ
  let v (i : Fin P.n) := x i + θ (P.step i)*P.step i
  let d (i : Fin P.n) := |f (t i)-f (v i)|
  let w (i : Fin P.n) := d i * P.step i
  have hstep (i : Fin P.n) : y i < x i+r := by
    have H : P.step i ≤ P.mesh := Finset.le_sup' (fun i => P.step i) (Finset.mem_univ i)
    have H' := H.trans_lt hP
    change y i - x i < r at H'
    linarith
  have hd (i : Fin P.n) : d i ≤ 2*M := by
    have ht' := ht i
    have hv := theta_mem P θ HT i
    have ha := (point_mem P i.castSucc).1
    have hb' := (point_mem P i.succ).2
    have H₁ := HM (t i) ⟨ha.trans ht'.1, ht'.2.trans hb'⟩
    have H₂ := HM (v i) ⟨ha.trans hv.1, hv.2.trans hb'⟩
    dsimp [d]
    linarith [abs_sub (f (t i)) (f (v i))]
  have hwn (i : Fin P.n) : 0 ≤ w i := mul_nonneg (abs_nonneg _) (step_pos P i).le
  let U := Finset.univ.filter fun i => x i < a+L
  let V := Finset.univ.filter fun i => b-L ≤ x i
  let S (k : Fin K) (j : Fin N) :=
    Finset.univ.filter fun i =>
      base a L r k.val j.val ≤ x i ∧ x i < base a L r k.val j.val+r
  have hU : (∑ i ∈ U, w i) ≤ (2*M)*(2*L) := by
    have H := weighted_bound P d U a (a+2*L) (2*M) (by linarith) (by linarith)
      (fun i hi => by
        have hi' := (Finset.mem_filter.mp hi).2
        exact ⟨(point_mem P i.castSucc).1, by change y i ≤ a+2*L; linarith [hstep i]⟩)
      (fun i _ => hd i)
    dsimp [w]
    convert H using 1 <;> ring
  have hV : (∑ i ∈ V, w i) ≤ (2*M)*L := by
    have H := weighted_bound P d V (b-L) b (2*M) (by linarith) (by linarith)
      (fun i hi => ⟨(Finset.mem_filter.mp hi).2,(point_mem P i.succ).2⟩)
      (fun i _ => hd i)
    dsimp [w]
    convert H using 1 <;> ring
  have hs (k : Fin K) (j : Fin N) (i : Fin P.n) (hi : i ∈ S k j) :
      base a L r k.val j.val ≤ x i ∧ y i ≤ base a L r k.val j.val+2*r := by
    have H := (Finset.mem_filter.mp hi).2
    exact ⟨H.1, by linarith [H.2,hstep i]⟩
  have hc (i : Fin P.n) : i ∈ U ∨ i ∈ V ∨ ∃ k j, i ∈ S k j := by
    by_cases h₁ : x i < a+L
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁⟩)
    by_cases h₂ : b-L ≤ x i
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₂⟩))
    obtain ⟨j,hj₁,hj₂⟩ := exists_cell (x i-(a+L)) L hLp N (by linarith)
      (by rw [hb] at h₂; linarith)
    obtain ⟨k,hk₁,hk₂⟩ := exists_cell (x i-(a+L)-(j.val:ℝ)*L) r hr K
      (by linarith) (by rw [hK]; linarith)
    refine Or.inr (Or.inr ⟨k,j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩)
    dsimp [base]
    constructor <;> linarith
  have hcolor (k : Fin K) : h*(∑ j, ∑ i ∈ S k j, w i) ≤ 2*r*E := by
    have hk : (k.val:ℝ)*r ≤ L-r := by
      have H : (k.val:ℝ)+1 ≤ (K:ℝ) := by exact_mod_cast k.isLt
      have H' := mul_le_mul_of_nonneg_right H hr.le
      linarith
    have hchoose (j : Fin N) := pick (S k j) t v f (base a L r k.val j.val) r hr.le
      (fun i hi => by
        have H := hs k j i hi
        have ht' := ht i
        have hv := theta_mem P θ HT i
        exact ⟨⟨H.1.trans ht'.1,ht'.2.trans H.2⟩,⟨H.1.trans hv.1,hv.2.trans H.2⟩⟩)
    choose p q hp hq hn hmax using hchoose
    have pA := grid_sum hN hb hr hL hk hD f θ HM HT HA p hp
    have qA := grid_sum hN hb hr hL hk hD f θ HM HT HA q hq
    have hsum : h*(∑ j, (f (p j)-f (q j))) ≤ E := by
      have h₁ := (abs_lt.mp pA).2
      have h₂ := (abs_lt.mp qA).1
      let B := η + M*(b-a-(N:ℝ)*h)
      change (∑ j, f (p j)*h)-A < B at h₁
      change -B < (∑ j, f (q j)*h)-A at h₂
      have He : h*(∑ j, (f (p j)-f (q j))) =
          ∑ j, (f (p j)*h-f (q j)*h) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [He, Finset.sum_sub_distrib]
      change _ ≤ 2*B
      linarith
    have hW : (∑ j, ∑ i ∈ S k j, w i) ≤ (2*r)*(∑ j, (f (p j)-f (q j))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have H := weighted_bound P d (S k j) (base a L r k.val j.val)
        (base a L r k.val j.val+2*r) (f (p j)-f (q j)) (by linarith) (hn j)
        (hs k j) (hmax j)
      calc
        _ ≤ (f (p j)-f (q j))*((base a L r k.val j.val+2*r)-base a L r k.val j.val) := H
        _ = _ := by ring
    calc
      _ ≤ h*((2*r)*(∑ j, (f (p j)-f (q j)))) := mul_le_mul_of_nonneg_left hW hh.le
      _ = (2*r)*(h*(∑ j, (f (p j)-f (q j)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by linarith)
  have hgrid : (∑ k, ∑ j, ∑ i ∈ S k j, w i) ≤ 4*E := by
    apply le_of_mul_le_mul_left ?_ hh
    calc
      _ = ∑ k, h*(∑ j, ∑ i ∈ S k j, w i) := Finset.mul_sum _ _ _
      _ ≤ ∑ _k : Fin K, 2*r*E := Finset.sum_le_sum fun k _ => hcolor k
      _ = 2*L*E := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc
          _ = 2*((K:ℝ)*r)*E := by ring
          _ = _ := by rw [hK]
      _ ≤ h*(4*E) := by nlinarith [mul_le_mul_of_nonneg_right hhalf hE]
  have htotal := cover_sum w hwn U V S hc
  have hdiff : |taggedRiemannSum f P t - thetaRiemannSum f θ P| ≤ ∑ i, w i := by
    unfold taggedRiemannSum thetaRiemannSum
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |f (t i)*P.step i - f (v i)*P.step i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        change |f (t i)*P.step i-f (v i)*P.step i| = |f (t i)-f (v i)| * P.step i
        rw [← sub_mul, abs_mul, abs_of_pos (step_pos P i)]
  dsimp [E, h] at hgrid
  linarith

end OMA.Mo326830

open OMA.Mo326830

theorem OMA.solution : type_of% @OMA.S_mo_326830.main := by
  intro a b hab f θ hbounded HT hconv
  obtain ⟨M,HM⟩ := hbounded
  obtain ⟨A,H⟩ := hconv
  have hM : 0 ≤ M := (abs_nonneg _).trans (HM a ⟨le_rfl,hab.le⟩)
  refine ⟨A,?_⟩
  intro ε hε
  let η := ε/100
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨D,hD,HA⟩ := H η hη
  obtain ⟨n,hn⟩ := exists_nat_gt (max (3*(b-a)/D) ((M+1)*(b-a)/η))
  let N := n+1
  have hN : 0 < N := by dsimp [N]; omega
  have hden : 0 < (N:ℝ)+2 := by positivity
  have hnn : (n:ℝ) < (N:ℝ)+2 := by simp [N]; linarith
  let L := (b-a)/((N:ℝ)+2)
  have hLp : 0 < L := div_pos (sub_pos.mpr hab) hden
  have hLD : 3*L < D := by
    have H₁ := (le_max_left (3*(b-a)/D) ((M+1)*(b-a)/η)).trans_lt (hn.trans hnn)
    have H₂ := (div_lt_iff₀ hD).mp H₁
    dsimp [L]
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hden).mpr (by simpa [mul_comm] using H₂)
  have hLM : (M+1)*L < η := by
    have H₁ := (le_max_right (3*(b-a)/D) ((M+1)*(b-a)/η)).trans_lt (hn.trans hnn)
    have H₂ := (div_lt_iff₀ hη).mp H₁
    dsimp [L]
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hden).mpr (by simpa [mul_comm] using H₂)
  have hb : b = a + ((N:ℝ)+2)*L := by
    have HH : L*((N:ℝ)+2) = b-a := (div_mul_cancel₀ _ hden.ne')
    linarith
  obtain ⟨K,hK⟩ := exists_nat_gt (max 6 (3*M*(b-a)/η))
  have hK6 : (6:ℝ) < (K:ℝ) := (le_max_left _ _).trans_lt hK
  have hKp : 0 < (K:ℝ) := by linarith
  have hKM : 3*M*(b-a)/(K:ℝ) < η := by
    have HH : 3*M*(b-a)/η < (K:ℝ) := (le_max_right _ _).trans_lt hK
    exact (div_lt_iff₀ hKp).mpr (by simpa [mul_comm] using (div_lt_iff₀ hη).mp HH)
  let r := L/(K:ℝ)
  have hr : 0 < r := div_pos hLp hKp
  have hKr : (K:ℝ)*r = L := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hKp.ne'
  have hL : 6*r ≤ L := by
    rw [← hKr]
    exact mul_le_mul_of_nonneg_right hK6.le hr.le
  have hML : M*L < η := by nlinarith
  have hMr : 3*M*((N:ℝ)*r) < η := by
    have HH : (N:ℝ)*L ≤ b-a := by rw [hb]; linarith
    have H₂ := mul_le_mul_of_nonneg_left HH (show 0 ≤ 3*M by positivity)
    have H₃ : 3*M*((N:ℝ)*r) ≤ 3*M*(b-a)/(K:ℝ) := by
      apply (le_div_iff₀ hKp).mpr
      calc
        _ = 3*M*((N:ℝ)*((K:ℝ)*r)) := by ring
        _ ≤ _ := by rw [hKr]; exact H₂
    exact H₃.trans_lt hKM
  have hrem : M*(b-a-(N:ℝ)*(L-3*r)) < 3*η := by
    have He : b-a-(N:ℝ)*(L-3*r) = 2*L+3*((N:ℝ)*r) := by rw [hb]; ring
    rw [He]
    nlinarith
  refine ⟨r,hr,?_⟩
  intro P hP t ht
  have h₁ := estimate hN hb hr hL hKr hLD hM hη f θ HM HT HA P hP t ht
  have h₂ := HA P (hP.trans (show r < D by linarith))
  have h₃ : |taggedRiemannSum f P t - A| ≤
      |taggedRiemannSum f P t-thetaRiemannSum f θ P|+|thetaRiemannSum f θ P-A| := by
    rw [← sub_add_sub_cancel (taggedRiemannSum f P t) (thetaRiemannSum f θ P) A]
    exact abs_add_le _ _
  dsimp [η] at *
  linarith
