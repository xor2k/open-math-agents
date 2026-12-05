import OMAStatements.S_mo_223384
open OMA.S_mo_223384
open Set Matrix

namespace OMA223384

abbrev Disk := ↥(Metric.ball (0 : ℂ) 1)
abbrev X := StoneCech Disk
abbrev A := C(X, ℂ)
abbrev E := ℝ × ℂ

noncomputable def shrink (z : ℂ) : Disk :=
  ⟨(1 + ‖z‖)⁻¹ • z, by
    have hp : 0 < 1 + ‖z‖ := by positivity
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp), inv_mul_eq_div]
    exact (div_lt_one hp).2 (by linarith)⟩

lemma shrink_cont : Continuous shrink := by
  apply Continuous.subtype_mk
  exact ((continuous_const.add continuous_norm).inv₀ (by intro z; exact (by positivity : 0 < 1 + ‖z‖).ne')).smul continuous_id

lemma shrink_surj : Function.Surjective shrink := by
  intro x
  have hx : ‖(x : ℂ)‖ < 1 := by
        have h := x.property
        rwa [Metric.mem_ball, dist_zero_right] at h
  have hp : 0 < 1 - ‖(x : ℂ)‖ := by linarith
  refine ⟨(1 - ‖(x : ℂ)‖)⁻¹ • (x : ℂ), Subtype.ext ?_⟩
  change (1 + ‖(1 - ‖(x : ℂ)‖)⁻¹ • (x : ℂ)‖)⁻¹ •
    ((1 - ‖(x : ℂ)‖)⁻¹ • (x : ℂ)) = (x : ℂ)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), smul_smul]
  have hh : (1 + (1 - ‖(x : ℂ)‖)⁻¹ * ‖(x : ℂ)‖)⁻¹ *
      (1 - ‖(x : ℂ)‖)⁻¹ = 1 := by
    have he : 1 + (1 - ‖(x : ℂ)‖)⁻¹ * ‖(x : ℂ)‖ =
        (1 - ‖(x : ℂ)‖)⁻¹ := by field_simp; ring
    rw [he, inv_inv, mul_inv_cancel₀ hp.ne']
  rw [hh, one_smul]

lemma avoid (f : C(X,E)) (ε : ℝ) (hε : 0 < ε) :
    ∃ h : C(X,E), dist h f < ε ∧ ∀ x, h x ≠ 0 := by
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let p : ℂ → E := f ∘ stoneCechUnit ∘ shrink
  have hp : Continuous p := f.continuous.comp (continuous_stoneCechUnit.comp shrink_cont)
  obtain ⟨g, hg, hd, _⟩ := hp.exists_contDiff_approx 1 continuous_const (fun _ => hδ)
  have hc : Dense (range g)ᶜ := hg.dense_compl_range_of_finrank_lt_finrank (by
    simp [E, Module.finrank_prod, Complex.finrank_real_complex])
  obtain ⟨y, hy, hy'⟩ := hc.inter_open_nonempty (Metric.ball 0 δ) Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self hδ⟩
  change y ∉ range g at hy'
  have hyn : ‖y‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hy
  let v : ℂ → E := fun z => g z - y
  have hv : Continuous v := hg.continuous.sub continuous_const
  have hv0 (z : ℂ) : v z ≠ 0 := fun h => hy' ⟨z, sub_eq_zero.mp h⟩
  let adjust : E → E := fun w => (max δ ‖w‖ / ‖w‖) • w
  have ha (w : E) (hw : w ≠ 0) : ‖adjust w‖ = max δ ‖w‖ := by
    have hn := norm_pos_iff.mpr hw
    rw [show adjust w = (max δ ‖w‖ / ‖w‖) • w from rfl, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
  have hb (w : E) (hw : w ≠ 0) : dist (adjust w) w ≤ δ := by
    have hn := norm_pos_iff.mpr hw
    have he : max δ ‖w‖ / ‖w‖ - 1 = (max δ ‖w‖ - ‖w‖) / ‖w‖ := by
      field_simp
    rw [dist_eq_norm, show adjust w - w = (max δ ‖w‖ / ‖w‖ - 1) • w by
      rw [sub_smul, one_smul], he, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr (le_max_right _ _)) hn.le),
      div_mul_cancel₀ _ hn.ne']
    rcases le_total δ ‖w‖ with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith [norm_nonneg w]
  let back : Disk → ℂ := fun x => (1 - ‖(x : ℂ)‖)⁻¹ • (x : ℂ)
  have hback : Continuous back := by
    have hh : Continuous (fun x : Disk => (1 - ‖(x : ℂ)‖)⁻¹) :=
      (continuous_const.sub (continuous_norm.comp continuous_subtype_val)).inv₀ (by
        intro x
        have h := x.property
        rw [Metric.mem_ball, dist_zero_right] at h
        change 1 - ‖(x : ℂ)‖ ≠ 0
        linarith)
    exact hh.smul continuous_subtype_val
  have hsh (x : Disk) : shrink (back x) = x := by
    obtain ⟨z, hz⟩ := shrink_surj x
    have hp : 0 < 1 + ‖z‖ := by positivity
    have he : 1 - (1 + ‖z‖)⁻¹ * ‖z‖ = (1 + ‖z‖)⁻¹ := by field_simp; ring
    rw [← hz]
    apply congrArg shrink
    change (1 - ‖(1 + ‖z‖)⁻¹ • z‖)⁻¹ • ((1 + ‖z‖)⁻¹ • z) = z
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), he, inv_inv,
      smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  let F : Disk → E := fun x => adjust (v (back x))
  have hF : Continuous F :=
    ((continuous_const.max (continuous_norm.comp (hv.comp hback))).div
      (continuous_norm.comp (hv.comp hback))
      (fun x => (norm_pos_iff.mpr (hv0 (back x))).ne')).smul (hv.comp hback)
  have hFlo (x : Disk) : δ ≤ ‖F x‖ := by
    change δ ≤ ‖adjust (v (back x))‖
    rw [ha _ (hv0 _)]
    exact le_max_left _ _
  have hFd (x : Disk) : dist (F x) (f (stoneCechUnit x)) ≤ 3 * δ := by
    have h₁ := hb (v (back x)) (hv0 _)
    have h₂ : dist (v (back x)) (g (back x)) = ‖y‖ := by
      rw [dist_eq_norm]; simp [v, sub_sub_cancel_left, norm_neg]
    have h₃ := hd (back x)
    change dist (g (back x)) (f (stoneCechUnit (shrink (back x)))) < δ at h₃
    rw [hsh] at h₃
    have ht := dist_triangle (F x) (v (back x)) (f (stoneCechUnit x))
    have ht' := dist_triangle (v (back x)) (g (back x)) (f (stoneCechUnit x))
    change dist (F x) (v (back x)) ≤ δ at h₁
    linarith
  let R := ‖f‖ + 3 * δ
  have hFR (x : Disk) : F x ∈ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have ht := norm_le_norm_sub_add (F x) (f (stoneCechUnit x))
    have ht' := f.norm_coe_le_norm (stoneCechUnit x)
    rw [← dist_eq_norm] at ht
    dsimp [R]
    linarith [hFd x]
  letI : CompactSpace (Metric.closedBall (0 : E) R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let H : X → Metric.closedBall (0 : E) R := stoneCechExtend (hF.subtype_mk hFR)
  let h : C(X,E) := ⟨fun x => H x, continuous_subtype_val.comp (continuous_stoneCechExtend _)⟩
  have he (x : Disk) : h (stoneCechUnit x) = F x :=
    congrArg Subtype.val (stoneCechExtend_stoneCechUnit (hF.subtype_mk hFR) x)
  have hdense := @denseRange_stoneCechUnit Disk _
  refine ⟨h, ?_, ?_⟩
  · have hh (x : X) : dist (h x) (f x) ≤ 3 * δ := by
      refine hdense.induction_on (p := fun x => dist (h x) (f x) ≤ 3 * δ) x
        (isClosed_le (h.continuous.dist f.continuous) continuous_const) ?_
      intro z
      change dist (h (stoneCechUnit z)) (f (stoneCechUnit z)) ≤ 3 * δ
      rw [he]
      exact hFd z
    exact (ContinuousMap.dist_le (by positivity : 0 ≤ 3 * δ)).2 hh |>.trans_lt (by dsimp [δ]; linarith)
  · intro x
    have hh : δ ≤ ‖h x‖ := by
      refine hdense.induction_on (p := fun x => δ ≤ ‖h x‖) x
        (isClosed_le continuous_const h.continuous.norm) ?_
      intro z
      change δ ≤ ‖h (stoneCechUnit z)‖
      rw [he]
      exact hFlo z
    intro hz
    rw [hz, norm_zero] at hh
    linarith

end OMA223384
namespace OMA223384

abbrev U (ι : Type) [Fintype ι] [DecidableEq ι] := {M : Matrix ι ι A | IsUnit M}

lemma mat_cont {T m n : Type} [TopologicalSpace T] {F : T → Matrix m n A}
    (h : ∀ i j, Continuous (fun t => F t i j)) : Continuous F :=
  continuous_pi fun i => continuous_pi fun j => h i j

lemma entry_cont {m n : Type} (i : m) (j : n) :
    Continuous (fun M : Matrix m n A => M i j) :=
  (continuous_apply j).comp (continuous_apply i)

lemma units_open {ι : Type} [Fintype ι] [DecidableEq ι] : IsOpen (U ι) := by
  have hd : Continuous (Matrix.det : Matrix ι ι A → A) := by
    classical
    change Continuous (fun M : Matrix ι ι A => M.det)
    simp only [Matrix.det_apply]
    fun_prop (disch := exact entry_cont _ _)
  have he : IsOpen {a : A | IsUnit a} := Units.isOpen
  simpa only [U, preimage_setOf_eq, Matrix.isUnit_iff_isUnit_det] using he.preimage hd

lemma map_join {T S : Type} [TopologicalSpace T] [TopologicalSpace S]
    {s : Set T} {r : Set S} {x y : T} (h : JoinedIn s x y)
    {f : T → S} (hf : Continuous f) (hr : MapsTo f s r) :
    JoinedIn r (f x) (f y) :=
  (h.map hf).mono (image_subset_iff.mpr hr)

lemma path_join {T : Type} [TopologicalSpace T] {s : Set T} {x y : T}
    (F : unitInterval → T) (hF : Continuous F) (h0 : F 0 = x) (h1 : F 1 = y)
    (hs : ∀ t, F t ∈ s) : JoinedIn s x y :=
  ⟨⟨⟨F, hF⟩, h0, h1⟩, hs⟩

lemma scalar_unit (a : A) (ha : ∀ x, a x ≠ 0) : IsUnit a := by
  let b : A := ⟨fun x => (a x)⁻¹, a.continuous.inv₀ ha⟩
  apply IsUnit.of_mul_eq_one b
  ext x
  exact mul_inv_cancel₀ (ha x)

lemma perturb {ι : Type} [Fintype ι] [DecidableEq ι] (g : Matrix ι ι A)
    (hg : IsUnit g) (p i : ι) (hi : i ≠ p) :
    ∃ G : Matrix ι ι A, JoinedIn (U ι) g G ∧
      ∀ x, ((G p p x).im, G i p x) ≠ (0 : E) := by
  let f : C(X,E) := ⟨fun x => ((g p p x).im, g i p x),
    (Complex.continuous_im.comp (g p p).continuous).prodMk (g i p).continuous⟩
  let diag : C(X,E) → A := fun h =>
    ⟨fun x => ((g p p x).re : ℂ) + ((h x).1 : ℂ) * Complex.I, by
      have hc := (g p p).continuous
      have hh := h.continuous
      fun_prop⟩
  let off : C(X,E) → A := fun h => ⟨fun x => (h x).2, continuous_snd.comp h.continuous⟩
  let F : C(X,E) → Matrix ι ι A := fun h a b =>
    if b = p then if a = p then diag h else if a = i then off h else g a b else g a b
  have hdiag : Continuous diag := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun t : C(X,E) × X =>
      ((g p p t.2).re : ℂ) + ((t.1 t.2).1 : ℂ) * Complex.I)
    have hc := (g p p).continuous
    have hh : Continuous (fun t : C(X,E) × X => t.1 t.2) := continuous_eval
    fun_prop
  have hoff : Continuous off := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.comp continuous_eval
  have hF : Continuous F := by
    apply mat_cont
    intro a b
    change Continuous (fun h => if b = p then if a = p then diag h else if a = i then off h else g a b else g a b)
    split_ifs
    · exact hdiag
    · exact hoff
    · exact continuous_const
    · exact continuous_const
  have hgf : F f = g := by
    ext a b x
    by_cases h : b = p
    · subst b
      by_cases ha : a = p
      · subst a
        simp [F, diag, f, Complex.re_add_im]
      · by_cases hb : a = i
        · subst a
          simp [F, off, f, hi]
        · simp [F, ha, hb]
    · simp [F, h]
  have hopen : IsOpen (F ⁻¹' U ι) := units_open.preimage hF
  have hmem : f ∈ F ⁻¹' U ι := by simpa [U, hgf] using hg
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hopen f hmem
  obtain ⟨h, hh, hn⟩ := avoid f ε hε
  refine ⟨F h, ?_, ?_⟩
  · rw [← hgf]
    have hj : JoinedIn (Metric.ball f ε) f h :=
      (convex_ball f ε).isPathConnected ⟨f, Metric.mem_ball_self hε⟩
        |>.joinedIn _ (Metric.mem_ball_self hε) _ hh
    exact map_join hj hF hb
  · intro x
    simpa [F, diag, off, hi] using hn x

end OMA223384
namespace OMA223384

lemma blocks_cont {T m n : Type} [TopologicalSpace T]
    {a : T → Matrix m m A} {b : T → Matrix m n A}
    {c : T → Matrix n m A} {d : T → Matrix n n A}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun t => fromBlocks (a t) (b t) (c t) (d t)) := by
  apply mat_cont
  rintro (i | i) (j | j)
  exacts [(entry_cont i j).comp ha, (entry_cont i j).comp hb,
    (entry_cont i j).comp hc, (entry_cont i j).comp hd]

lemma mul_cont' {T ι : Type} [TopologicalSpace T] [Fintype ι]
    {a b : T → Matrix ι ι A} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t => a t * b t) := by
  apply mat_cont
  intro i j
  simp only [Matrix.mul_apply]
  exact continuous_finset_sum _ (fun k _ => ((entry_cont i k).comp ha).mul ((entry_cont k j).comp hb))

lemma smul_cont' {m n : Type} (a : Matrix m n A) :
    Continuous (fun t : unitInterval => (t : ℝ) • a) := by
  apply mat_cont
  intro i j
  change Continuous (fun t : unitInterval => (t : ℝ) • a i j)
  exact continuous_subtype_val.smul continuous_const

lemma lower_join {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (c : Matrix n m A) :
    JoinedIn (U (m ⊕ n)) 1 (fromBlocks 1 0 c 1) := by
  apply path_join (fun t => fromBlocks 1 0 ((t : ℝ) • c) 1)
    (blocks_cont continuous_const continuous_const (smul_cont' c) continuous_const)
  · simp [Matrix.fromBlocks_one]
  · simp
  · intro t
    change IsUnit _
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₁₂]
    simp

lemma upper_join {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (b : Matrix m n A) :
    JoinedIn (U (m ⊕ n)) 1 (fromBlocks 1 b 0 1) := by
  apply path_join (fun t => fromBlocks 1 ((t : ℝ) • b) 0 1)
    (blocks_cont continuous_const (smul_cont' b) continuous_const continuous_const)
  · simp [Matrix.fromBlocks_one]
  · simp
  · intro t
    change IsUnit _
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁]
    simp

lemma join_left {ι : Type} [Fintype ι] [DecidableEq ι] {a b : Matrix ι ι A}
    (h : JoinedIn (U ι) a b) {g : Matrix ι ι A} (hg : IsUnit g) :
    JoinedIn (U ι) (a * g) (b * g) :=
  map_join h (mul_cont' continuous_id continuous_const) (fun _ hx => hx.mul hg)

lemma join_right {ι : Type} [Fintype ι] [DecidableEq ι] {a b : Matrix ι ι A}
    (h : JoinedIn (U ι) a b) {g : Matrix ι ι A} (hg : IsUnit g) :
    JoinedIn (U ι) (g * a) (g * b) :=
  map_join h (mul_cont' continuous_const continuous_id) (fun _ hx => hg.mul hx)

lemma block_unit {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {a : Matrix m m A} {d : Matrix n n A} :
    IsUnit (fromBlocks a 0 0 d) ↔ IsUnit a ∧ IsUnit d := by
  simp only [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₁₂, IsUnit.mul_iff]

lemma block_join {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {a b : Matrix m m A} (h : JoinedIn (U m) a b) {d : Matrix n n A}
    (hd : IsUnit d) :
    JoinedIn (U (m ⊕ n)) (fromBlocks a 0 0 d) (fromBlocks b 0 0 d) :=
  map_join h (blocks_cont continuous_id continuous_const continuous_const continuous_const)
    (fun _ hx => block_unit.mpr ⟨hx, hd⟩)

lemma reduce_blocks {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (g : Matrix (m ⊕ n) (m ⊕ n) A) (hg : IsUnit g) (hd : IsUnit g.toBlocks₂₂) :
    ∃ a : Matrix m m A, JoinedIn (U (m ⊕ n)) g (fromBlocks a 0 0 g.toBlocks₂₂) := by
  let a := g.toBlocks₁₁
  let b := g.toBlocks₁₂
  let c := g.toBlocks₂₁
  let d := g.toBlocks₂₂
  let v : Matrix n n A := ↑(hd.unit⁻¹)
  have hv : d * v = 1 := calc
    d * v = ↑(hd.unit * hd.unit⁻¹) := congrArg (fun x => x * v) hd.unit_spec.symm
    _ = 1 := by simp
  have hv' : v * d = 1 := calc
    v * d = ↑(hd.unit⁻¹ * hd.unit) := congrArg (fun x => v * x) hd.unit_spec.symm
    _ = 1 := by simp
  have he : d * (v * c) = c := by rw [← Matrix.mul_assoc, hv, Matrix.one_mul]
  have he' : b * v * d = b := by rw [Matrix.mul_assoc, hv', Matrix.mul_one]
  have hbg : fromBlocks a b c d = g := Matrix.fromBlocks_toBlocks g
  let a' := a - b * (v * c)
  have hj := join_right (lower_join (-(v * c))) hg
  rw [mul_one, ← hbg, Matrix.fromBlocks_multiply] at hj
  have hj' : JoinedIn (U (m ⊕ n)) g (fromBlocks a' b 0 d) := by
    simpa [hbg, a', sub_eq_add_neg, he] using hj
  have hk := join_left (upper_join (-(b * v))) (g := fromBlocks a' b 0 d) hj'.target_mem
  rw [one_mul, Matrix.fromBlocks_multiply] at hk
  refine ⟨a', hj'.trans ?_⟩
  simpa [he'] using hk

lemma better_pivot (a b : A) (h : ∀ x, ((a x).im, b x) ≠ (0 : E)) :
    ∃ c : A, ∀ x, ((a + c * b) x).im = 0 → ((a + c * b) x).re = 1 := by
  let d : X → ℝ := fun x => (a x).im ^ 2 + Complex.normSq (b x)
  have hd : ∀ x, d x ≠ 0 := by
    intro x hz
    have hh : 0 ≤ Complex.normSq (b x) := Complex.normSq_nonneg _
    have hi : (a x).im = 0 := by
      change (a x).im ^ 2 + Complex.normSq (b x) = 0 at hz
      nlinarith
    have hb : b x = 0 := by
      apply Complex.normSq_eq_zero.mp
      change (a x).im ^ 2 + Complex.normSq (b x) = 0 at hz
      rw [hi, zero_pow (by decide), zero_add] at hz
      exact hz
    exact h x (by simp [hi, hb])
  have hdcont : Continuous d := by
    dsimp [d]
    have ha := a.continuous
    have hb := b.continuous
    fun_prop
  let q : X → ℝ := fun x => (1 - (a x).re) / d x
  have hq : Continuous q := (continuous_const.sub (Complex.continuous_re.comp a.continuous)).div hdcont hd
  let c : A := ⟨fun x => (q x : ℂ) * (starRingEnd ℂ) (b x),
    (Complex.continuous_ofReal.comp hq).mul (continuous_star.comp b.continuous)⟩
  refine ⟨c, fun x => ?_⟩
  have he : (q x : ℂ) * (starRingEnd ℂ) (b x) * b x = ((q x * Complex.normSq (b x) : ℝ) : ℂ) := by
    rw [mul_assoc, mul_comm ((starRingEnd ℂ) (b x)), Complex.mul_conj, Complex.ofReal_mul]
  change (a x + (q x : ℂ) * (starRingEnd ℂ) (b x) * b x).im = 0 →
    (a x + (q x : ℂ) * (starRingEnd ℂ) (b x) * b x).re = 1
  rw [he]
  simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.add_re, Complex.ofReal_re]
  intro hi
  have hdn := hd x
  change (a x).im ^ 2 + Complex.normSq (b x) ≠ 0 at hdn
  simp only [hi, zero_pow (by decide : 2 ≠ 0), zero_add] at hdn
  simp [q, d, hi, hdn]

end OMA223384
namespace OMA223384

lemma pivot_path {m : Type} [Fintype m] [DecidableEq m] (a : Matrix m m A)
    (ha : IsUnit a) (d : Matrix (Fin 1) (Fin 1) A)
    (hd : ∀ x, (d 0 0 x).im = 0 → (d 0 0 x).re = 1) :
    JoinedIn (U (m ⊕ Fin 1)) (fromBlocks a 0 0 d) (fromBlocks a 0 0 1) := by
  let e : unitInterval → A := fun t => (1 - (t : ℝ)) • (d 0 0 - 1) + 1
  have he : Continuous e :=
    (((continuous_const.sub continuous_subtype_val).smul continuous_const).add continuous_const)
  let F : unitInterval → Matrix (Fin 1) (Fin 1) A := fun t _ _ => e t
  have hF : Continuous F := mat_cont (fun _ _ => he)
  have he0 : F 0 = d := by
    ext i j x
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    simp [F, e]
  have he1 : F 1 = 1 := by
    ext i j x
    have hi : i = j := Subsingleton.elim _ _
    simp [F, e, Matrix.one_apply, hi]
  refine path_join (fun t => fromBlocks a 0 0 (F t))
    (blocks_cont continuous_const continuous_const continuous_const hF)
    (by rw [he0]) (by rw [he1]) ?_
  intro t
  apply block_unit.mpr
  refine ⟨ha, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
  apply scalar_unit
  intro x hz
  change ((1 - (t : ℝ)) • (d 0 0 x - 1) + 1 : ℂ) = 0 at hz
  have hi := congrArg Complex.im hz
  have hr := congrArg Complex.re hz
  simp only [Complex.add_im, Complex.smul_im, Complex.sub_im, Complex.one_im,
    sub_zero, add_zero, Complex.zero_im] at hi
  simp only [Complex.add_re, Complex.smul_re, Complex.sub_re, Complex.one_re,
    Complex.zero_re] at hr
  rcases mul_eq_zero.mp hi with h | h
  · simp [h] at hr
  · simp [hd x h] at hr

lemma split_step {m : Type} [Fintype m] [DecidableEq m] (i : m)
    (g : Matrix (m ⊕ Fin 1) (m ⊕ Fin 1) A) (hg : IsUnit g) :
    ∃ a : Matrix m m A, IsUnit a ∧ JoinedIn (U (m ⊕ Fin 1)) g (fromBlocks a 0 0 1) := by
  let p : m ⊕ Fin 1 := Sum.inr 0
  let j : m ⊕ Fin 1 := Sum.inl i
  obtain ⟨G, hG, hp⟩ := perturb g hg p j (by simp [p, j])
  obtain ⟨c, hc⟩ := better_pivot (G p p) (G j p) hp
  let L : Matrix (Fin 1) m A := fun _ k => if k = i then c else 0
  let H : Matrix (m ⊕ Fin 1) (m ⊕ Fin 1) A := fromBlocks 1 0 L 1 * G
  have hH : JoinedIn (U (m ⊕ Fin 1)) G H := by
    simpa [H] using join_left (lower_join L) (g := G) hG.target_mem
  have hval : H.toBlocks₂₂ 0 0 = G p p + c * G j p := by
    change H p p = _
    simp [H, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply,
      L, p, j, ite_mul, add_comm]
  have hd : ∀ x, (H.toBlocks₂₂ 0 0 x).im = 0 → (H.toBlocks₂₂ 0 0 x).re = 1 := by
    simpa only [hval] using hc
  have hu : IsUnit H.toBlocks₂₂ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
    apply scalar_unit
    intro x h
    have hh := hd x (by rw [h, Complex.zero_im])
    simpa [h] using hh
  obtain ⟨a, ha⟩ := reduce_blocks H hH.target_mem hu
  have hau : IsUnit a := (block_unit.mp ha.target_mem).1
  exact ⟨a, hau, hG.trans (hH.trans (ha.trans (pivot_path a hau _ hd)))⟩

lemma reindex_cont {m n : Type} [Fintype m] [Fintype n] (e : m ≃ n) :
    Continuous (Matrix.reindexRingEquiv A e) := by
  apply mat_cont
  intro i j
  exact entry_cont (e.symm i) (e.symm j)

lemma reindex_join {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) {a b : Matrix m m A} (h : JoinedIn (U m) a b) :
    JoinedIn (U n) (Matrix.reindexRingEquiv A e a) (Matrix.reindexRingEquiv A e b) :=
  map_join h (reindex_cont e) (fun _ hx => hx.map (Matrix.reindexRingEquiv A e).toMonoidHom)

end OMA223384
namespace OMA223384

noncomputable def target {ι : Type} [DecidableEq ι] (i : ι) (u : Aˣ) : Matrix ι ι A :=
  Matrix.diagonal (fun j => if j = i then (u : A) else 1)

lemma reindex_back {m n : Type} [Fintype m] [Fintype n] (e : m ≃ n)
    (M : Matrix n n A) :
    Matrix.reindexRingEquiv A e (Matrix.reindexRingEquiv A e.symm M) = M := by
  apply Matrix.ext
  intro i j
  change M (e (e.symm i)) (e (e.symm j)) = M i j
  simp

lemma target_step {n : ℕ} (u : Aˣ)
    (e : Fin (n + 1) ⊕ Fin 1 ≃ Fin (n + 1 + 1))
    (he : e (Sum.inl 0) = 0) :
    Matrix.reindexRingEquiv A e.symm (target 0 u) =
      fromBlocks (target (0 : Fin (n + 1)) u) 0 0 1 := by
  apply Matrix.ext
  intro i j
  change target 0 u (e i) (e j) = _
  rcases i with i | i <;> rcases j with j | j <;>
    simp [target, Matrix.diagonal_apply, Matrix.one_apply, Matrix.fromBlocks,
      ← he, e.injective.eq_iff]

lemma reduce_fin (n : ℕ) (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (hg : IsUnit g) :
    ∃ u : Aˣ, JoinedIn (U (Fin (n + 1))) g (target 0 u) := by
  induction n with
  | zero =>
    have hu : IsUnit (g 0 0) :=
      Matrix.det_fin_one g ▸ (Matrix.isUnit_iff_isUnit_det g).mp hg
    refine ⟨hu.unit, ?_⟩
    have h : target (0 : Fin 1) hu.unit = g := by
      apply Matrix.ext
      intro i j
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst i
      subst j
      simp [target, hu.unit_spec]
    rw [h]
    exact JoinedIn.refl hg
  | succ n ih =>
    let e : Fin (n + 1) ⊕ Fin 1 ≃ Fin (n + 1 + 1) := finSumFinEquiv
    let G := Matrix.reindexRingEquiv A e.symm g
    have hG : IsUnit G := hg.map (Matrix.reindexRingEquiv A e.symm).toMonoidHom
    obtain ⟨a, ha, hj⟩ := split_step (0 : Fin (n + 1)) G hG
    obtain ⟨u, hu⟩ := ih a ha
    have h := hj.trans (block_join hu (isUnit_one : IsUnit (1 : Matrix (Fin 1) (Fin 1) A)))
    have he : e (Sum.inl 0) = 0 := by apply Fin.ext; rfl
    rw [← target_step u e he] at h
    exact ⟨u, by simpa only [G, reindex_back] using reindex_join e h⟩

lemma empty_block {m : Type} [Fintype m] [DecidableEq m] (g : Matrix m m A) :
    Matrix.reindexRingEquiv A (Equiv.sumEmpty m (Fin 0)).symm g =
      fromBlocks g 0 0 (1 : Matrix (Fin 0) (Fin 0) A) := by
  apply Matrix.ext
  rintro (i | i) (j | j)
  · rfl
  · exact Fin.elim0 j
  · exact Fin.elim0 i
  · exact Fin.elim0 i

lemma empty_target {m : Type} [Fintype m] [DecidableEq m] (i : m) (u : Aˣ) :
    Matrix.reindexRingEquiv A (Equiv.sumEmpty m (Fin 0)).symm (target i u) =
      target (Sum.inl i : m ⊕ Fin 0) u := by
  apply Matrix.ext
  rintro (a | a) (b | b)
  · change target i u a b = target (Sum.inl i : m ⊕ Fin 0) u (Sum.inl a) (Sum.inl b)
    simp [target, Matrix.diagonal_apply]
  · exact Fin.elim0 b
  · exact Fin.elim0 a
  · exact Fin.elim0 a

lemma joined_connected {T : Type} [TopologicalSpace T] {s : Set T} {a b : T}
    (h : JoinedIn s a b) : b ∈ connectedComponentIn s a := by
  have hp := (isPathConnected_pathComponentIn h.source_mem).isConnected.isPreconnected
  exact hp.subset_connectedComponentIn (mem_pathComponentIn_self h.source_mem)
    (fun _ hx => JoinedIn.target_mem hx) h

end OMA223384

theorem OMA.solution : type_of% @OMA.S_mo_223384.main := by
  classical
  intro A' n g
  obtain ⟨u, hu⟩ := OMA223384.reduce_fin n g g.isUnit
  refine ⟨u, 0, ?_⟩
  have h := OMA223384.reindex_join (Equiv.sumEmpty (Fin (n + 1)) (Fin 0)).symm hu
  rw [OMA223384.empty_block, OMA223384.empty_target] at h
  exact OMA223384.joined_connected h.symm
