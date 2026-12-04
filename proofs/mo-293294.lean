import OMAStatements.S_mo_293294
import Mathlib

open OMA.S_mo_293294
open Finset

lemma oma_env_le (L : Finset (ℝ × ℝ)) (x y : ℝ)
    (h : ∀ l ∈ insert (0, 0) L, l.1 * x + l.2 ≤ y) : envelope L x ≤ y := by
  classical
  unfold envelope
  exact Finset.sup'_le _ _ h

lemma oma_le_env (L : Finset (ℝ × ℝ)) (x : ℝ) (l : ℝ × ℝ)
    (h : l ∈ insert (0, 0) L) : l.1 * x + l.2 ≤ envelope L x := by
  classical
  unfold envelope
  exact Finset.le_sup' (fun k : ℝ × ℝ => k.1*x+k.2) h

lemma oma_env_nonneg (L : Finset (ℝ × ℝ)) (x : ℝ) : 0 ≤ envelope L x := by
  classical
  simpa using oma_le_env L x (0, 0) (Finset.mem_insert_self _ _)

lemma oma_env_convex (L : Finset (ℝ × ℝ)) :
    ConvexOn ℝ (Set.Icc 0 1) (envelope L) := by
  classical
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  apply oma_env_le
  intro l hl
  have h₁ := mul_le_mul_of_nonneg_left (oma_le_env L x l hl) ha
  have h₂ := mul_le_mul_of_nonneg_left (oma_le_env L y l hl) hb
  simp only [smul_eq_mul] at *
  nlinarith [congrArg (fun c : ℝ => c * l.2) hab]

lemma oma_env_cont (L : Finset (ℝ × ℝ)) : Continuous (envelope L) := by
  classical
  let S := insert (0, 0) L
  have hn : S.Nonempty := ⟨(0, 0), Finset.mem_insert_self _ _⟩
  have he : envelope L = S.sup' hn (fun (l : ℝ × ℝ) (x : ℝ) => l.1*x+l.2) := by
    funext x
    rw [Finset.sup'_apply]
    rfl
  rw [he]
  apply Continuous.finset_sup'
  intro l hl
  fun_prop

lemma oma_curve_upper {θ : ℝ} {f : ℝ → ℝ} (hf : Curve θ f) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : f x ≤ 1 - x := by
  have h : f ((1-x) • (0 : ℝ) + x • (1 : ℝ)) ≤ (1-x) • f 0 + x • f 1 :=
    hf.2.2.2.1.2 (by simp) (by simp) (sub_nonneg.mpr hx.2) hx.1 (by ring)
  simpa [hf.2.2.2.2.1, hf.2.2.2.2.2.2.1, smul_eq_mul] using h

lemma oma_env_curve {θ : ℝ} {L : Finset (ℝ × ℝ)}
    (hθ : 0 < θ) (hθ' : θ < 1 / 2)
    (h0 : envelope L 0 = 1) (ht : envelope L θ = θ) (h1 : envelope L 1 = 0) :
    Curve θ (envelope L) := by
  refine ⟨hθ, hθ', (oma_env_cont L).continuousOn, oma_env_convex L, h0, ht, h1, ?_⟩
  intro x hx
  refine ⟨oma_env_nonneg _ _, ?_⟩
  have h : envelope L ((1-x) • (0 : ℝ) + x • (1 : ℝ)) ≤
      (1-x) • envelope L 0 + x • envelope L 1 :=
    (oma_env_convex L).2 (by simp) (by simp) (sub_nonneg.mpr hx.2) hx.1 (by ring)
  simp [h0, h1, smul_eq_mul] at h
  linarith [hx.1]

noncomputable def oma_chord (f : ℝ → ℝ) (a b : ℝ) : ℝ × ℝ :=
  let m := (f b - f a) / (b - a)
  (m, f a - m * a)

lemma oma_chord_inside {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc 0 1) f)
    {a b x : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    f x ≤ (oma_chord f a b).1 * x + (oma_chord f a b).2 := by
  rcases hax.eq_or_lt with rfl | hax
  · simp [oma_chord]
  have h := hf.secant_mono ha hx hb hax.ne' hab.ne' hxb
  have hh := (div_le_iff₀ (sub_pos.mpr hax)).mp h
  dsimp [oma_chord]
  linarith only [hh]

lemma oma_chord_outside {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc 0 1) f)
    {a b x : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hab : a < b) (hout : x ≤ a ∨ b ≤ x) :
    (oma_chord f a b).1 * x + (oma_chord f a b).2 ≤ f x := by
  rcases hout with h | h
  · rcases h.eq_or_lt with rfl | h
    · simp [oma_chord]
    have hs := hf.secant_mono ha hx hb h.ne hab.ne' (h.le.trans hab.le)
    have hh := (div_le_iff_of_neg (sub_neg.mpr h)).mp hs
    dsimp [oma_chord]
    linarith only [hh]
  · have hax := hab.trans_le h
    have hs := hf.secant_mono ha hb hx hab.ne' hax.ne' h
    have hh := (le_div_iff₀ (sub_pos.mpr hax)).mp hs
    dsimp [oma_chord]
    linarith only [hh]

def oma_weighted {n : ℕ} (a b : ℝ) (p r : Fin n → ℝ) : ℝ :=
  ∑ u : Fin n → Bool, min (a * mass p u) (b * mass r u)

lemma oma_weighted_succ {n : ℕ} (a b : ℝ) (p r : Fin (n+1) → ℝ) :
    oma_weighted a b p r =
      ∑ v : Bool, oma_weighted (a * bern (p 0) v) (b * bern (r 0) v)
        (fun i => p i.succ) (fun i => r i.succ) := by
  unfold oma_weighted
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type]
  congr 1
  funext v
  apply Finset.sum_congr rfl
  intro u hu
  simp [mass, Fin.prod_univ_succ, Fin.consEquiv, mul_assoc]

lemma oma_pair_mono {A B p r s : ℝ} (hB : 0 ≤ B)
    (hp : 0 ≤ p) (hps : p ≤ s) (hsr : s ≤ r) (hr : r ≤ 1) :
    min (A*p) (B*r) + min (A*(1-p)) (B*(1-r)) ≤
      min (A*p) (B*s) + min (A*(1-p)) (B*(1-s)) := by
  have h₁ : min (A*p) (B*r) + min (A*(1-p)) (B*(1-r)) ≤ A := by
    linarith [min_le_left (A*p) (B*r), min_le_left (A*(1-p)) (B*(1-r))]
  have h₂ : min (A*p) (B*r) + min (A*(1-p)) (B*(1-r)) ≤ B := by
    linarith [min_le_right (A*p) (B*r), min_le_right (A*(1-p)) (B*(1-r))]
  rcases le_total (A*p) (B*s) with h | h <;>
    rcases le_total (A*(1-p)) (B*(1-s)) with h' | h'
  · rw [min_eq_left h, min_eq_left h']
    linarith
  · rw [min_eq_left h, min_eq_right h']
    have hh := mul_le_mul_of_nonneg_left (show 1-r ≤ 1-s by linarith) hB
    linarith [min_le_left (A*p) (B*r), min_le_right (A*(1-p)) (B*(1-r))]
  · rw [min_eq_right h, min_eq_left h']
    rcases le_total A B with hAB | hBA
    · have h₃ := mul_le_mul_of_nonneg_right hAB hp
      have h₄ := mul_le_mul_of_nonneg_left hps hB
      linarith
    · have h₃ := mul_le_mul_of_nonneg_right hBA (show 0 ≤ 1-p by linarith)
      have h₄ := mul_le_mul_of_nonneg_left (show 1-s ≤ 1-p by linarith) hB
      linarith
  · rw [min_eq_right h, min_eq_right h']
    linarith

lemma oma_bern_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (v : Bool) :
    0 ≤ bern p v := by
  cases v <;> simp [bern, hp, sub_nonneg.mpr hp']

lemma oma_weighted_mono {n : ℕ} (a b : ℝ) (p r s : Fin n → ℝ)
    (hb : 0 ≤ b) (hp : ∀ i, 0 ≤ p i)
    (hps : ∀ i, p i ≤ s i) (hsr : ∀ i, s i ≤ r i) (hr : ∀ i, r i ≤ 1) :
    oma_weighted a b p r ≤ oma_weighted a b p s := by
  induction n generalizing a b with
  | zero =>
    have he : r = s := funext fun i => Fin.elim0 i
    rw [he]
  | succ n ih =>
    let w : Fin (n+1) → ℝ := Fin.cons (r 0) (fun i => s i.succ)
    calc
      oma_weighted a b p r ≤ oma_weighted a b p w := by
        rw [oma_weighted_succ, oma_weighted_succ]
        apply Finset.sum_le_sum
        intro v hv
        simpa [w] using ih (a * bern (p 0) v) (b * bern (r 0) v)
          (fun i => p i.succ) (fun i => r i.succ) (fun i => s i.succ)
          (mul_nonneg hb (oma_bern_nonneg (by linarith [hp 0, hps 0, hsr 0]) (hr 0) v))
          (fun i => hp i.succ) (fun i => hps i.succ) (fun i => hsr i.succ) (fun i => hr i.succ)
      _ ≤ oma_weighted a b p s := by
        rw [oma_weighted_succ, oma_weighted_succ]
        simp only [w, Fin.cons_zero, Fin.cons_succ, Fintype.sum_bool, bern, Bool.false_eq_true,
          ↓reduceIte]
        unfold oma_weighted
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro u hu
        have hmass (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1) :
            0 ≤ mass q u :=
          Finset.prod_nonneg fun i _ => oma_bern_nonneg (hq i) (hq' i) (u i)
        have hB := mul_nonneg hb (hmass (fun i => s i.succ)
          (fun i => (hp i.succ).trans (hps i.succ)) (fun i => (hsr i.succ).trans (hr i.succ)))
        have hh := oma_pair_mono (A := a * mass (fun i => p i.succ) u) hB (hp 0) (hps 0) (hsr 0) (hr 0)
        simpa only [mul_right_comm, add_comm] using hh

lemma oma_risk_mono {n : ℕ} (p q Q : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hQ : ∀ i, p i ≤ 1 - Q i)
    (hqQ : ∀ i, q i ≤ Q i) (hq : ∀ i, 0 ≤ q i) :
    risk p q ≤ risk p Q := by
  have h := oma_weighted_mono 1 1 p (fun i => 1-q i) (fun i => 1-Q i)
    (by norm_num) hp hQ (fun i => sub_le_sub_left (hqQ i) 1)
    (fun i => by linarith [hq i])
  unfold oma_weighted at h
  simp only [one_mul] at h
  exact div_le_div_of_nonneg_right h (by norm_num)

set_option maxHeartbeats 1500000 in
lemma oma_polygon {n : ℕ} {θ : ℝ} {f : ℝ → ℝ} (hf : Curve θ f)
    (x : Fin n → Rate) :
    ∃ L : Finset (ℝ × ℝ), L.card ≤ n+2 ∧
      envelope L 0 = 1 ∧ envelope L θ = θ ∧ envelope L 1 = 0 ∧
      (∀ i, envelope L (x i) = f (x i)) ∧
      ∀ z : Rate, f z ≤ envelope L z := by
  classical
  let S : Finset ℝ := insert 0 (insert θ (Finset.univ.image fun i : Fin n => (x i : ℝ)))
  let T := insert 1 S
  let A := S.filter fun a => a < 1
  have h0S : (0 : ℝ) ∈ S := Finset.mem_insert_self _ _
  have htS : θ ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hxS (i : Fin n) : (x i : ℝ) ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have h1T : (1 : ℝ) ∈ T := Finset.mem_insert_self _ _
  have hST {z : ℝ} (hz : z ∈ S) : z ∈ T := Finset.mem_insert_of_mem hz
  have hT (z : ℝ) (hz : z ∈ T) : z ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [T, S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hz
    rcases hz with rfl | rfl | rfl | ⟨i, rfl⟩
    · simp
    · simp
    · exact ⟨hf.1.le, by linarith [hf.2.1]⟩
    · exact (x i).2
  have hcard : S.card ≤ n+2 := calc
    S.card ≤ (insert θ (Finset.univ.image fun i : Fin n => (x i : ℝ))).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ (Finset.univ.image fun i : Fin n => (x i : ℝ)).card + 1 + 1 :=
      Nat.add_le_add_right (Finset.card_insert_le _ _) _
    _ ≤ n+2 := by
      have hh : (Finset.univ.image fun i : Fin n => (x i : ℝ)).card ≤ n :=
        Finset.card_image_le.trans (by simp)
      omega
  have hsucc (a : A) : ∃ b ∈ T, (a : ℝ) < b ∧ ∀ z ∈ T, (a : ℝ) < z → b ≤ z := by
    have ha := (Finset.mem_filter.mp a.2).2
    let B := T.filter fun z => (a : ℝ) < z
    have hn : B.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨h1T, ha⟩⟩
    have hm := Finset.mem_filter.mp (Finset.min'_mem B hn)
    exact ⟨B.min' hn, hm.1, hm.2, fun z hz haz =>
      Finset.min'_le B z (Finset.mem_filter.mpr ⟨hz, haz⟩)⟩
  choose b hb hlt hnear using hsucc
  let L : Finset (ℝ × ℝ) := A.attach.image fun (a : A) => oma_chord f (a : ℝ) (b a)
  have haT (a : A) : (a : ℝ) ∈ T := hST (Finset.mem_filter.mp a.2).1
  have hupper (z : ℝ) (hz : z ∈ T) : envelope L z ≤ f z := by
    apply oma_env_le
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simpa using (hf.2.2.2.2.2.2.2 z (hT z hz)).1
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hl
      apply oma_chord_outside hf.2.2.2.1 (hT a (haT a)) (hT _ (hb a)) (hT z hz) (hlt a)
      by_cases h : (a : ℝ) < z
      · exact Or.inr (hnear a z hz h)
      · exact Or.inl (le_of_not_gt h)
  have hlower (z : Rate) : f z ≤ envelope L z := by
    rcases z.2.2.eq_or_lt with hz | hz
    · rw [hz, hf.2.2.2.2.2.2.1]
      exact oma_env_nonneg L 1
    · let C := S.filter fun a => a ≤ (z : ℝ)
      have hn : C.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0S, z.2.1⟩⟩
      have hm := Finset.mem_filter.mp (Finset.max'_mem C hn)
      let a : A := ⟨C.max' hn, Finset.mem_filter.mpr ⟨hm.1, hm.2.trans_lt hz⟩⟩
      have hzb : (z : ℝ) ≤ b a := by
        by_contra! h
        have hbs : b a ∈ S := by
          rcases Finset.mem_insert.mp (hb a) with he | he
          · linarith
          · exact he
        have hh := Finset.le_max' C (b a) (Finset.mem_filter.mpr ⟨hbs, h.le⟩)
        exact (not_lt_of_ge hh) (hlt a)
      have hline : oma_chord f a (b a) ∈ L :=
        Finset.mem_image_of_mem _ (Finset.mem_attach A a)
      exact (oma_chord_inside hf.2.2.2.1 (hT a (haT a)) (hT _ (hb a))
        z.2 (hlt a) hm.2 hzb).trans
          (oma_le_env L z _ (Finset.mem_insert_of_mem hline))
  have heq (z : ℝ) (hz : z ∈ T) : envelope L z = f z :=
    le_antisymm (hupper z hz) (hlower ⟨z, hT z hz⟩)
  refine ⟨L, Finset.card_image_le.trans ?_, ?_, ?_, ?_, ?_, hlower⟩
  · rw [Finset.card_attach]
    exact (Finset.card_filter_le _ _).trans hcard
  · exact (heq 0 (hST h0S)).trans hf.2.2.2.2.1
  · exact (heq θ (hST htS)).trans hf.2.2.2.2.2.1
  · exact (heq 1 h1T).trans hf.2.2.2.2.2.2.1
  · exact fun i => heq _ (hST (hxS i))

lemma oma_risk_nonneg {n : ℕ} (p q : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ risk p q := by
  unfold risk
  apply div_nonneg _ (by norm_num)
  apply Finset.sum_nonneg
  intro u hu
  apply le_min
  · exact Finset.prod_nonneg fun i _ => oma_bern_nonneg (hp i).1 (hp i).2 (u i)
  · exact Finset.prod_nonneg fun i _ =>
      oma_bern_nonneg (sub_nonneg.mpr (hq i).2) (by linarith [(hq i).1]) (u i)

lemma oma_common_bdd {n : ℕ} {θ : ℝ} {f : ℝ → ℝ} (hf : Curve θ f) :
    BddBelow (Set.range fun z : Rate => risk (fun _ : Fin n => (z : ℝ)) (fun _ => f z)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact oma_risk_nonneg _ _ (fun _ => z.2) (fun _ => hf.2.2.2.2.2.2.2 z z.2)

lemma oma_cont_risk {n : ℕ} {X : Type*} [TopologicalSpace X]
    (p q : Fin n → X → ℝ) (hp : ∀ i, Continuous (p i)) (hq : ∀ i, Continuous (q i)) :
    Continuous (fun x => risk (fun i => p i x) (fun i => q i x)) := by
  have hbern (g : X → ℝ) (hg : Continuous g) (v : Bool) :
      Continuous (fun x => bern (g x) v) := by
    cases v <;> simp only [bern, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  unfold risk
  apply Continuous.div_const
  apply continuous_finsetSum
  intro u hu
  apply Continuous.min
  · unfold mass
    exact continuous_finsetProd _ fun i _ => hbern _ (hp i) _
  · unfold mass
    exact continuous_finsetProd _ fun i _ => hbern _ (continuous_const.sub (hq i)) _

lemma oma_attain {n : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∃ x : Fin n → Rate,
      risk (fun i => (x i : ℝ)) (fun i => f (x i)) = separateError n f := by
  let g : (Fin n → Rate) → ℝ := fun x => risk (fun i => (x i : ℝ)) (fun i => f (x i))
  have : CompactSpace Rate := isCompact_iff_compactSpace.mp isCompact_Icc
  have hg : Continuous g := by
    apply oma_cont_risk
    · intro i
      exact continuous_subtype_val.comp (continuous_apply i)
    · intro i
      exact (continuousOn_iff_continuous_domRestrict.mp hf).comp (continuous_apply i)
  have hn : (Set.univ : Set (Fin n → Rate)).Nonempty :=
    ⟨fun _ => ⟨0, by simp⟩, Set.mem_univ _⟩
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn hn hg.continuousOn
  have hh (y : Fin n → Rate) : g x ≤ g y := hx (Set.mem_univ y)
  have hb : BddBelow (Set.range g) := ⟨g x, by rintro _ ⟨y, rfl⟩; exact hh y⟩
  refine ⟨x, le_antisymm ?_ ?_⟩
  · exact le_csInf ⟨g x, ⟨x, rfl⟩⟩ (by rintro _ ⟨y, rfl⟩; exact hh y)
  · exact csInf_le hb ⟨x, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_293294.main := by
  intro n _hn t
  constructor
  · rintro ⟨θ, f, hf, ht⟩
    obtain ⟨x, hx⟩ := oma_attain (n := n) hf.2.2.1
    obtain ⟨L, hcard, h0, hθ, h1, hmatch, hdom⟩ := oma_polygon hf x
    have hcurve := oma_env_curve hf.1 hf.2.1 h0 hθ h1
    refine ⟨θ, L, x, hf.1, hf.2.1, hcard, h0, hθ, h1, ?_⟩
    intro z
    have hc : commonError n f ≤ risk (fun _ : Fin n => (z : ℝ)) (fun _ => f z) :=
      csInf_le (oma_common_bdd hf) ⟨z, rfl⟩
    have hm := oma_risk_mono (fun _ : Fin n => (z : ℝ)) (fun _ => f z)
      (fun _ => envelope L z) (fun _ => z.2.1)
      (fun _ => by linarith [oma_curve_upper hcurve z.2])
      (fun _ => hdom z) (fun _ => (hf.2.2.2.2.2.2.2 z z.2).1)
    have he : (fun i => envelope L (x i)) = (fun i => f (x i)) := funext hmatch
    rw [he, hx]
    unfold gain at ht
    linarith
  · rintro ⟨θ, L, x, hθ, hθ', _hcard, h0, he, h1, ht⟩
    let f := envelope L
    have hf : Curve θ f := oma_env_curve hθ hθ' h0 he h1
    refine ⟨θ, f, hf, ?_⟩
    have hs : separateError n f ≤ risk (fun i => (x i : ℝ)) (fun i => f (x i)) := by
      have hb : BddBelow (Set.range fun z : Fin n → Rate =>
          risk (fun i => (z i : ℝ)) (fun i => f (z i))) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact oma_risk_nonneg _ _ (fun i => (z i).2)
          (fun i => hf.2.2.2.2.2.2.2 (z i) (z i).2)
      exact csInf_le hb ⟨x, rfl⟩
    have hc : t + risk (fun i => (x i : ℝ)) (fun i => f (x i)) ≤ commonError n f := by
      apply le_csInf
      · exact ⟨_, ⟨(⟨0, by simp⟩ : Rate), rfl⟩⟩
      · rintro _ ⟨z, rfl⟩
        exact ht z
    unfold gain
    linarith
