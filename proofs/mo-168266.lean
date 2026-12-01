import OMAStatements.S_mo_168266

/-!
Proof of the quadratic bound on realized membership vectors of polygonal arrangements
(`OMA.S_mo_168266`).

Each edge's `onEdge` and `crosses` predicates depend only on the signs (`< 0`, `= 0`, `> 0`)
of five affine forms (`det e p`, `p.1 - e.1.1`, `p.1 - e.2.1`, `p.2 - e.1.2`, `p.2 - e.2.2`),
so `membership polys p` is determined by the `Fin 3` sign pattern of at most `5 * (polys.length * m)`
affine forms on `ℝ × ℝ`. By convexity of sign fibers, `L` 1D affine forms realize at most
`1 + 2 * L` sign patterns, and inductively adding each 2D affine form splits or preserves
existing witness regions along its zero line, giving at most `1 + 2 * L^2` realized sign patterns.
-/

namespace OMA.MO168266

open scoped Classical
open OMA.S_mo_168266

private noncomputable def signOf (x : ℝ) : Fin 3 :=
  if x < 0 then 0 else if x = 0 then 1 else 2

private lemma signOf_eq_iff {u v : ℝ} (h : signOf u = signOf v) :
    (u < 0 ↔ v < 0) ∧ (u = 0 ↔ v = 0) ∧ (0 < u ↔ 0 < v) := by
  unfold signOf at h
  rcases lt_trichotomy u 0 with hu | hu | hu <;>
  rcases lt_trichotomy v 0 with hv | hv | hv
  · exact ⟨by simp [hu, hv], by constructor <;> intro <;> linarith, by constructor <;> intro <;> linarith⟩
  · simp [hu, hv] at h
  · simp [hu, ne_of_gt hv, not_lt_of_gt hv] at h
  · simp [hu, hv] at h
  · exact ⟨by constructor <;> intro <;> linarith, by simp [hu, hv], by constructor <;> intro <;> linarith⟩
  · simp [hu, ne_of_gt hv, not_lt_of_gt hv] at h
  · simp [hv, ne_of_gt hu, not_lt_of_gt hu] at h
  · simp [hv, ne_of_gt hu, not_lt_of_gt hu] at h
  · exact ⟨by constructor <;> intro <;> linarith, by constructor <;> intro <;> linarith, by simp [hu, hv]⟩

private lemma signOf_convex {u v t : ℝ} (h : signOf u = signOf v) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    signOf ((1 - t) * u + t * v) = signOf u := by
  have ⟨hlt, heq, hgt⟩ := signOf_eq_iff h
  rcases lt_trichotomy u 0 with hu | hu | hu
  · have hv : v < 0 := hlt.mp hu
    have hc : (1 - t) * u + t * v < 0 := by
      by_cases h0 : t = 0
      · subst h0; linarith
      · have : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
        nlinarith
    simp [signOf, hu, hc]
  · have hv : v = 0 := heq.mp hu
    simp [signOf, hu, hv]
  · have hv : 0 < v := hgt.mp hu
    have hc : 0 < (1 - t) * u + t * v := by
      by_cases h0 : t = 0
      · subst h0; linarith
      · have : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
        nlinarith
    simp [signOf, not_lt_of_gt hu, ne_of_gt hu, not_lt_of_gt hc, ne_of_gt hc]

private lemma exists_zero_convex {u v : ℝ} (h : signOf u ≠ signOf v) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1 - t) * u + t * v = 0 := by
  by_cases hu0 : u = 0
  · exact ⟨0, le_rfl, zero_le_one, by simp [hu0]⟩
  · by_cases hv0 : v = 0
    · exact ⟨1, zero_le_one, le_rfl, by simp [hv0]⟩
    · have huv : (u < 0 ∧ 0 < v) ∨ (0 < u ∧ v < 0) := by
        rcases lt_trichotomy u 0 with hu | hu | hu
        · rcases lt_trichotomy v 0 with hv | hv | hv
          · exfalso; apply h; simp [signOf, hu, hv]
          · exact absurd hv hv0
          · exact Or.inl ⟨hu, hv⟩
        · exact absurd hu hu0
        · rcases lt_trichotomy v 0 with hv | hv | hv
          · exact Or.inr ⟨hu, hv⟩
          · exact absurd hv hv0
          · exfalso; apply h; simp [signOf, not_lt_of_gt hu, ne_of_gt hu, not_lt_of_gt hv, ne_of_gt hv]
      have hne : v - u ≠ 0 := by
        rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      refine ⟨-u / (v - u), ?_, ?_, ?_⟩
      · rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact div_nonneg (by linarith) (by linarith)
        · exact div_nonneg_of_nonpos (by linarith) (by linarith)
      · rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [div_le_one (by linarith)]; linarith
        · rw [div_le_one_of_neg (by linarith)]; linarith
      · field_simp [hne]; ring

private def eval1D (f : ℝ × ℝ) (t : ℝ) : ℝ := f.1 * t + f.2

private noncomputable def sig1D (fs : List (ℝ × ℝ)) (t : ℝ) : List (Fin 3) :=
  fs.map (fun f => signOf (eval1D f t))

private lemma sig1D_convex {fs : List (ℝ × ℝ)} {w t r : ℝ}
    (hsig : sig1D fs w = sig1D fs t) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    sig1D fs ((1 - r) * w + r * t) = sig1D fs t := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [sig1D, List.map_cons, List.cons.injEq] at hsig ⊢
    refine ⟨?_, ih hsig.2⟩
    have hev : eval1D f ((1 - r) * w + r * t) = (1 - r) * eval1D f w + r * eval1D f t := by
      simp [eval1D]; ring
    rw [hev, signOf_convex hsig.1 hr0 hr1, hsig.1]

private noncomputable def pick1D (fs : List (ℝ × ℝ)) (g : ℝ × ℝ) (s₀ : List (Fin 3))
    (c : Fin 3) : ℝ :=
  if h : ∃ t : ℝ, sig1D fs t = s₀ ∧ signOf (eval1D g t) = c then Classical.choose h else 0

private lemma witness_1D (fs : List (ℝ × ℝ)) :
    ∃ W : Finset ℝ, W.card ≤ 1 + 2 * fs.length ∧ ∀ t : ℝ, ∃ w ∈ W, sig1D fs w = sig1D fs t := by
  induction fs with
  | nil =>
    refine ⟨{0}, by simp, fun t => ⟨0, Finset.mem_singleton_self 0, rfl⟩⟩
  | cons g fs ih =>
    rcases ih with ⟨W, hWcard, hWcov⟩
    by_cases hg0 : g.1 = 0
    · refine ⟨W, by simp only [List.length_cons]; omega, ?_⟩
      intro t
      rcases hWcov t with ⟨w, hwW, hwsig⟩
      refine ⟨w, hwW, ?_⟩
      simp only [sig1D, List.map_cons, List.cons.injEq]
      refine ⟨?_, hwsig⟩
      simp [eval1D, hg0]
    · let t₀ : ℝ := -g.2 / g.1
      let s₀ : List (Fin 3) := sig1D fs t₀
      let W₀ : Finset ℝ := W.filter (fun w => sig1D fs w ≠ s₀)
      let W_hit : Finset ℝ := W.filter (fun w => sig1D fs w = s₀)
      have hsplit : W₀.card + W_hit.card = W.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2))]
        have hu : W₀ ∪ W_hit = W := by
          ext x
          simp only [W₀, W_hit, Finset.mem_union, Finset.mem_filter]
          tauto
        rw [hu]
      have hhit_pos : 1 ≤ W_hit.card := by
        rcases hWcov t₀ with ⟨w₀, hw₀W, hw₀sig⟩
        exact Finset.card_pos.mpr ⟨w₀, Finset.mem_filter.mpr ⟨hw₀W, hw₀sig⟩⟩
      let C : Finset (Fin 3) :=
        Finset.univ.filter (fun c => ∃ t : ℝ, sig1D fs t = s₀ ∧ signOf (eval1D g t) = c)
      let W_ext : Finset ℝ := C.image (pick1D fs g s₀)
      have hC_le : C.card ≤ 3 := by
        calc C.card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ C
          _ = 3 := Fintype.card_fin 3
      have hWext_le : W_ext.card ≤ 3 := le_trans Finset.card_image_le hC_le
      refine ⟨W₀ ∪ W_ext, ?_, ?_⟩
      · have : (W₀ ∪ W_ext).card ≤ W₀.card + W_ext.card := Finset.card_union_le _ _
        simp only [List.length_cons]
        omega
      · intro t
        by_cases hts : sig1D fs t = s₀
        · let c := signOf (eval1D g t)
          have hcC : c ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ c, t, hts, rfl⟩
          refine ⟨pick1D fs g s₀ c, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hcC), ?_⟩
          have hex : ∃ t' : ℝ, sig1D fs t' = s₀ ∧ signOf (eval1D g t') = c := ⟨t, hts, rfl⟩
          have hspec := Classical.choose_spec hex
          have hpick : pick1D fs g s₀ c = Classical.choose hex := dif_pos hex
          have hs1 : sig1D fs (Classical.choose hex) = s₀ := hspec.1
          simp only [sig1D, List.map_cons, List.cons.injEq]
          rw [hpick]
          refine ⟨by rw [hspec.2], ?_⟩
          exact hs1.trans hts.symm
        · rcases hWcov t with ⟨w, hwW, hwsig⟩
          have hwW0 : w ∈ W₀ := Finset.mem_filter.mpr ⟨hwW, by rw [hwsig]; exact hts⟩
          refine ⟨w, Finset.mem_union_left _ hwW0, ?_⟩
          simp only [sig1D, List.map_cons, List.cons.injEq]
          refine ⟨?_, hwsig⟩
          by_contra hneq
          rcases exists_zero_convex hneq with ⟨r, hr0, hr1, hzero⟩
          let t' := (1 - r) * w + r * t
          have heval : eval1D g t' = 0 := by
            have : eval1D g t' = (1 - r) * eval1D g w + r * eval1D g t := by
              simp [eval1D, t']; ring
            rw [this, hzero]
          have ht'_eq : t' = t₀ := by
            have : g.1 * t' + g.2 = 0 := heval
            simp only [t₀]
            field_simp [hg0]
            linarith
          have hs1 : sig1D fs t' = s₀ := by rw [ht'_eq]
          have hs2 : sig1D fs t' = sig1D fs t := sig1D_convex hwsig hr0 hr1
          exact hts (hs2.symm.trans hs1)

private def eval2D (f : ℝ × ℝ × ℝ) (p : Plane) : ℝ :=
  f.1 * p.1 + f.2.1 * p.2 + f.2.2

private noncomputable def sig2D (fs : List (ℝ × ℝ × ℝ)) (p : Plane) : List (Fin 3) :=
  fs.map (fun f => signOf (eval2D f p))

private lemma sig2D_convex {fs : List (ℝ × ℝ × ℝ)} {w p : Plane} {r : ℝ}
    (hsig : sig2D fs w = sig2D fs p) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    sig2D fs ((1 - r) * w.1 + r * p.1, (1 - r) * w.2 + r * p.2) = sig2D fs p := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [sig2D, List.map_cons, List.cons.injEq] at hsig ⊢
    refine ⟨?_, ih hsig.2⟩
    have hev : eval2D f ((1 - r) * w.1 + r * p.1, (1 - r) * w.2 + r * p.2) =
        (1 - r) * eval2D f w + r * eval2D f p := by
      simp [eval2D]; ring
    rw [hev, signOf_convex hsig.1 hr0 hr1, hsig.1]

private noncomputable def pick2D (fs : List (ℝ × ℝ × ℝ)) (g : ℝ × ℝ × ℝ)
    (sk : List (Fin 3) × Fin 3) : Plane :=
  if h : ∃ p : Plane, sig2D fs p = sk.1 ∧ signOf (eval2D g p) = sk.2 then
    Classical.choose h
  else (0, 0)

private lemma witness_2D (fs : List (ℝ × ℝ × ℝ)) :
    ∃ W : Finset Plane, W.card ≤ 1 + 2 * fs.length ^ 2 ∧
      ∀ p : Plane, ∃ w ∈ W, sig2D fs w = sig2D fs p := by
  induction fs with
  | nil =>
    refine ⟨{(0, 0)}, by simp, fun p => ⟨(0, 0), Finset.mem_singleton_self (0, 0), rfl⟩⟩
  | cons g fs ih =>
    rcases ih with ⟨W, hWcard, hWcov⟩
    rcases g with ⟨a, b, c⟩
    by_cases hab : a = 0 ∧ b = 0
    · refine ⟨W, ?_, ?_⟩
      · have hsq : fs.length ^ 2 ≤ (fs.length + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) 2
        simp only [List.length_cons]
        omega
      · intro p
        rcases hWcov p with ⟨w, hwW, hwsig⟩
        refine ⟨w, hwW, ?_⟩
        simp only [sig2D, List.map_cons, List.cons.injEq]
        refine ⟨?_, hwsig⟩
        simp [eval2D, hab.1, hab.2]
    · let d : ℝ := a ^ 2 + b ^ 2
      have hd_pos : 0 < d := by
        rcases not_and_or.mp hab with ha | hb
        · positivity
        · positivity
      have hd_ne : d ≠ 0 := ne_of_gt hd_pos
      let γ : ℝ → Plane := fun t => (-c * a / d - t * b, -c * b / d + t * a)
      have hγ_zero : ∀ t : ℝ, eval2D (a, b, c) (γ t) = 0 := by
        intro t
        simp only [eval2D, γ]
        field_simp [hd_ne]
        simp only [d]
        ring
      have hγ_surj : ∀ p : Plane, eval2D (a, b, c) p = 0 →
          ∃ t : ℝ, γ t = p := by
        intro p hp
        refine ⟨(-b * p.1 + a * p.2) / d, ?_⟩
        simp only [eval2D] at hp
        have hc : c = -(a * p.1 + b * p.2) := by linarith
        have hd0 : a ^ 2 + b ^ 2 ≠ 0 := hd_ne
        ext <;> (dsimp only [γ, d]; field_simp [hd0]; rw [hc]; ring)
      let pullback : ℝ × ℝ × ℝ → ℝ × ℝ := fun f =>
        (-f.1 * b + f.2.1 * a, f.1 * (-c * a / d) + f.2.1 * (-c * b / d) + f.2.2)
      have hpb_eval : ∀ f t, eval1D (pullback f) t = eval2D f (γ t) := by
        intro f t
        simp only [eval1D, eval2D, pullback, γ]
        ring
      let fs' : List (ℝ × ℝ) := fs.map pullback
      have hfs'_sig : ∀ t, sig1D fs' t = sig2D fs (γ t) := by
        intro t
        simp only [sig1D, sig2D, fs', List.map_map]
        refine List.map_congr_left ?_
        intro f _
        simp only [Function.comp_apply, hpb_eval]
      rcases witness_1D fs' with ⟨U, hUcard, hUcov⟩
      have hUlen : U.card ≤ 1 + 2 * fs.length := by
        simpa [fs'] using hUcard
      let S_line : Finset (List (Fin 3)) := U.image (fun t => sig2D fs (γ t))
      have hS_le : S_line.card ≤ 1 + 2 * fs.length :=
        le_trans Finset.card_image_le hUlen
      have hline_mem : ∀ p : Plane, eval2D (a, b, c) p = 0 → sig2D fs p ∈ S_line := by
        intro p hp
        rcases hγ_surj p hp with ⟨t, rfl⟩
        rcases hUcov t with ⟨u, huU, husig⟩
        have heq : sig2D fs (γ u) = sig2D fs (γ t) := by
          rw [← hfs'_sig u, ← hfs'_sig t, husig]
        rw [← heq]
        exact Finset.mem_image_of_mem _ huU
      let W_off : Finset Plane := W.filter (fun w => sig2D fs w ∉ S_line)
      let W_hit : Finset Plane := W.filter (fun w => sig2D fs w ∈ S_line)
      have hsplit : W_off.card + W_hit.card = W.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2))]
        have hu : W_off ∪ W_hit = W := by
          ext x
          simp only [W_off, W_hit, Finset.mem_union, Finset.mem_filter]
          tauto
        rw [hu]
      have hS_sub : S_line ⊆ W_hit.image (sig2D fs) := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨t, htU, rfl⟩
        rcases hWcov (γ t) with ⟨w, hwW, hwsig⟩
        refine Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwW, ?_⟩, hwsig⟩
        rw [hwsig]
        exact hline_mem (γ t) (hγ_zero t)
      have hS_hit : S_line.card ≤ W_hit.card :=
        le_trans (Finset.card_le_card hS_sub) Finset.card_image_le
      let P : Finset (List (Fin 3) × Fin 3) :=
        (S_line ×ˢ (Finset.univ : Finset (Fin 3))).filter
          (fun sk => ∃ p : Plane, sig2D fs p = sk.1 ∧ signOf (eval2D (a, b, c) p) = sk.2)
      let W_on : Finset Plane := P.image (pick2D fs (a, b, c))
      have hWon_le : W_on.card ≤ 3 * S_line.card := by
        calc W_on.card ≤ P.card := Finset.card_image_le
          _ ≤ (S_line ×ˢ (Finset.univ : Finset (Fin 3))).card := Finset.card_filter_le _ _
          _ = S_line.card * (Finset.univ : Finset (Fin 3)).card := Finset.card_product _ _
          _ = 3 * S_line.card := by simp [Fintype.card_fin, mul_comm]
      refine ⟨W_off ∪ W_on, ?_, ?_⟩
      · have hunion : (W_off ∪ W_on).card ≤ W_off.card + W_on.card := Finset.card_union_le _ _
        simp only [List.length_cons]
        nlinarith
      · intro p
        by_cases hps : sig2D fs p ∈ S_line
        · let sk : List (Fin 3) × Fin 3 := (sig2D fs p, signOf (eval2D (a, b, c) p))
          have hskP : sk ∈ P :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hps, Finset.mem_univ _⟩, p, rfl, rfl⟩
          refine ⟨pick2D fs (a, b, c) sk,
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ hskP), ?_⟩
          have hex : ∃ q : Plane, sig2D fs q = sk.1 ∧ signOf (eval2D (a, b, c) q) = sk.2 :=
            ⟨p, rfl, rfl⟩
          have hspec := Classical.choose_spec hex
          have hpick : pick2D fs (a, b, c) sk = Classical.choose hex := dif_pos hex
          have hsp : sig2D fs (Classical.choose hex) = sk.1 := hspec.1
          simp only [sig2D, List.map_cons, List.cons.injEq]
          rw [hpick]
          exact ⟨by rw [hspec.2], hsp⟩
        · rcases hWcov p with ⟨w, hwW, hwsig⟩
          have hwWoff : w ∈ W_off := Finset.mem_filter.mpr ⟨hwW, by rw [hwsig]; exact hps⟩
          refine ⟨w, Finset.mem_union_left _ hwWoff, ?_⟩
          simp only [sig2D, List.map_cons, List.cons.injEq]
          refine ⟨?_, hwsig⟩
          by_contra hneq
          rcases exists_zero_convex hneq with ⟨r, hr0, hr1, hzero⟩
          let p' : Plane := ((1 - r) * w.1 + r * p.1, (1 - r) * w.2 + r * p.2)
          have heval : eval2D (a, b, c) p' = 0 := by
            have : eval2D (a, b, c) p' =
                (1 - r) * eval2D (a, b, c) w + r * eval2D (a, b, c) p := by
              simp [eval2D, p']; ring
            rw [this, hzero]
          have hs1 : sig2D fs p' ∈ S_line := hline_mem p' heval
          have hs2 : sig2D fs p' = sig2D fs p := sig2D_convex hwsig hr0 hr1
          rw [hs2] at hs1
          exact hps hs1

private def edgeForms (e : Edge) : List (ℝ × ℝ × ℝ) :=
  [ (-(e.2.2 - e.1.2), e.2.1 - e.1.1, (e.2.2 - e.1.2) * e.1.1 - (e.2.1 - e.1.1) * e.1.2),
    (1, 0, -e.1.1),
    (1, 0, -e.2.1),
    (0, 1, -e.1.2),
    (0, 1, -e.2.2) ]

private lemma edgeForms_length (e : Edge) : (edgeForms e).length = 5 := rfl

private lemma forall_mem_of_sig2D_eq {fs : List (ℝ × ℝ × ℝ)} {w p : Plane}
    (h : sig2D fs w = sig2D fs p) :
    ∀ f ∈ fs, signOf (eval2D f w) = signOf (eval2D f p) := by
  induction fs with
  | nil => intro f hf; simp at hf
  | cons g fs ih =>
    simp only [sig2D, List.map_cons, List.cons.injEq] at h
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact h.1
    · exact ih h.2 f hf

private lemma between_iff_of_signs {a b u v : ℝ}
    (h1 : signOf (u - a) = signOf (v - a)) (h2 : signOf (u - b) = signOf (v - b)) :
    between a b u ↔ between a b v := by
  have ⟨hlt1, _, hgt1⟩ := signOf_eq_iff h1
  have ⟨hlt2, _, hgt2⟩ := signOf_eq_iff h2
  have ha : a ≤ u ↔ a ≤ v := by
    rw [← not_lt, ← not_lt]
    exact not_congr (by simpa [sub_lt_zero] using hlt1)
  have hu_le_a : u ≤ a ↔ v ≤ a := by
    rw [← not_lt, ← not_lt]
    exact not_congr (by simpa [sub_pos] using hgt1)
  have hb : b ≤ u ↔ b ≤ v := by
    rw [← not_lt, ← not_lt]
    exact not_congr (by simpa [sub_lt_zero] using hlt2)
  have hu_le_b : u ≤ b ↔ v ≤ b := by
    rw [← not_lt, ← not_lt]
    exact not_congr (by simpa [sub_pos] using hgt2)
  unfold between
  rw [ha, hu_le_b, hb, hu_le_a]

private lemma onEdge_crosses_iff {e : Edge} {w p : Plane}
    (h : ∀ f ∈ edgeForms e, signOf (eval2D f w) = signOf (eval2D f p)) :
    (onEdge e w ↔ onEdge e p) ∧ (crosses e w ↔ crosses e p) := by
  have h0 : signOf (det e w) = signOf (det e p) := by
    have := h (-(e.2.2 - e.1.2), e.2.1 - e.1.1,
        (e.2.2 - e.1.2) * e.1.1 - (e.2.1 - e.1.1) * e.1.2) (by simp [edgeForms])
    have hw : eval2D (-(e.2.2 - e.1.2), e.2.1 - e.1.1,
        (e.2.2 - e.1.2) * e.1.1 - (e.2.1 - e.1.1) * e.1.2) w = det e w := by
      simp [eval2D, det]; ring
    have hp : eval2D (-(e.2.2 - e.1.2), e.2.1 - e.1.1,
        (e.2.2 - e.1.2) * e.1.1 - (e.2.1 - e.1.1) * e.1.2) p = det e p := by
      simp [eval2D, det]; ring
    rwa [hw, hp] at this
  have h1 : signOf (w.1 - e.1.1) = signOf (p.1 - e.1.1) := by
    simpa [edgeForms, eval2D, sub_eq_add_neg] using h (1, 0, -e.1.1) (by simp [edgeForms])
  have h2 : signOf (w.1 - e.2.1) = signOf (p.1 - e.2.1) := by
    simpa [edgeForms, eval2D, sub_eq_add_neg] using h (1, 0, -e.2.1) (by simp [edgeForms])
  have h3 : signOf (w.2 - e.1.2) = signOf (p.2 - e.1.2) := by
    simpa [edgeForms, eval2D, sub_eq_add_neg] using h (0, 1, -e.1.2) (by simp [edgeForms])
  have h4 : signOf (w.2 - e.2.2) = signOf (p.2 - e.2.2) := by
    simpa [edgeForms, eval2D, sub_eq_add_neg] using h (0, 1, -e.2.2) (by simp [edgeForms])
  obtain ⟨hdet_lt, hdet_eq, hdet_gt⟩ := signOf_eq_iff h0
  obtain ⟨hy1_lt, _, _⟩ := signOf_eq_iff h3
  obtain ⟨hy2_lt, _, _⟩ := signOf_eq_iff h4
  have hy1_le : e.1.2 ≤ w.2 ↔ e.1.2 ≤ p.2 := by
    rw [← not_lt, ← not_lt]
    exact not_congr (by simpa [sub_lt_zero] using hy1_lt)
  have hy2_le : e.2.2 ≤ w.2 ↔ e.2.2 ≤ p.2 := by
    rw [← not_lt, ← not_lt]
    exact not_congr (by simpa [sub_lt_zero] using hy2_lt)
  have hy1_gt : w.2 < e.1.2 ↔ p.2 < e.1.2 := by
    simpa [sub_lt_zero] using hy1_lt
  have hy2_gt : w.2 < e.2.2 ↔ p.2 < e.2.2 := by
    simpa [sub_lt_zero] using hy2_lt
  constructor
  · unfold onEdge
    rw [hdet_eq, between_iff_of_signs h1 h2, between_iff_of_signs h3 h4]
  · unfold crosses
    rw [hy1_le, hy2_gt, hdet_gt, hy2_le, hy1_gt, hdet_lt]

private lemma length_flatMap_edgeForms (es : List Edge) :
    (es.flatMap edgeForms).length = 5 * es.length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp [List.flatMap_cons, edgeForms_length, ih]
    ring

private lemma length_flatten_le {m : ℕ} (polys : List (List Edge))
    (hm : ∀ es ∈ polys, es.length ≤ m) :
    polys.flatten.length ≤ polys.length * m := by
  induction polys with
  | nil => simp
  | cons es polys ih =>
    have h1 : es.length ≤ m := hm es (List.mem_cons_self)
    have h2 : polys.flatten.length ≤ polys.length * m :=
      ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

end OMA.MO168266

theorem OMA.solution : type_of% @OMA.S_mo_168266.main := by
  classical
  intro m polys hm
  let fs : List (ℝ × ℝ × ℝ) := polys.flatten.flatMap OMA.MO168266.edgeForms
  have hfs_len : fs.length ≤ 5 * (polys.length * m) := by
    calc fs.length = 5 * polys.flatten.length := OMA.MO168266.length_flatMap_edgeForms _
      _ ≤ 5 * (polys.length * m) := Nat.mul_le_mul_left 5 (OMA.MO168266.length_flatten_le polys hm)
  rcases OMA.MO168266.witness_2D fs with ⟨W, hWcard, hWcov⟩
  refine ⟨W, ?_, ?_⟩
  · have hsq : fs.length ^ 2 ≤ (5 * (polys.length * m)) ^ 2 := Nat.pow_le_pow_left hfs_len 2
    have hbound : 1 + 2 * fs.length ^ 2 ≤ 1 + 125 * (polys.length * m) ^ 2 := by nlinarith
    exact le_trans hWcard hbound
  · intro p
    rcases hWcov p with ⟨w, hwW, hwsig⟩
    refine ⟨w, hwW, ?_⟩
    have hmem_all := OMA.MO168266.forall_mem_of_sig2D_eq hwsig
    unfold OMA.S_mo_168266.membership
    refine List.map_congr_left ?_
    intro es hes
    have hedges : ∀ e ∈ es, (OMA.S_mo_168266.onEdge e w ↔ OMA.S_mo_168266.onEdge e p) ∧
        (OMA.S_mo_168266.crosses e w ↔ OMA.S_mo_168266.crosses e p) := by
      intro e he
      refine OMA.MO168266.onEdge_crosses_iff ?_
      intro f hf
      exact hmem_all f (List.mem_flatMap.mpr ⟨e, List.mem_flatten.mpr ⟨es, hes, he⟩, hf⟩)
    unfold OMA.S_mo_168266.inside
    congr 1
    apply propext
    have h1 : (∀ e ∈ es, ¬ OMA.S_mo_168266.onEdge e w) ↔
        (∀ e ∈ es, ¬ OMA.S_mo_168266.onEdge e p) := by
      constructor <;> intro h e he <;> [rw [← (hedges e he).1]; rw [(hedges e he).1]] <;> exact h e he
    have h2 : es.countP (fun e => decide (OMA.S_mo_168266.crosses e w)) =
        es.countP (fun e => decide (OMA.S_mo_168266.crosses e p)) := by
      refine List.countP_congr ?_
      intro e he
      by_cases hc : OMA.S_mo_168266.crosses e w
      · have hc' := (hedges e he).2.mp hc
        simp [hc, hc']
      · have hc' : ¬ OMA.S_mo_168266.crosses e p := fun h => hc ((hedges e he).2.mpr h)
        simp [hc, hc']
    rw [h1, h2]
