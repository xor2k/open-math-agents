import OMAStatements.S_mo_89077
import Mathlib


namespace OMA.P_mo_89077
open OMA.S_mo_89077 Complex

noncomputable def φ : RatI →+* ℂ where
  toFun w := ((w.re : ℚ) : ℂ) + ((w.im : ℚ) : ℂ) * I
  map_one' := by
    apply Complex.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' := by
    intro z w
    apply Complex.ext <;> simp
    ring
  map_zero' := by simp
  map_add' := by
    intro z w
    apply Complex.ext <;> simp

theorem φ_re (w : RatI) : (φ w).re = (w.re : ℝ) := by simp [φ]
theorem φ_im (w : RatI) : (φ w).im = (w.im : ℝ) := by simp [φ]

noncomputable def g (p : Polynomial ℤ) (x : ℝ × ℝ) : ℝ :=
  ‖(p.map (Int.castRingHom ℂ)).eval (⟨x.1, x.2⟩ : ℂ)‖ ^ 2

theorem g_cont (p : Polynomial ℤ) : Continuous (g p) := by
  have hc : (fun x : ℝ × ℝ => (⟨x.1, x.2⟩ : ℂ)) = fun x => (x.1 : ℂ) + x.2 * I := by
    funext x; apply Complex.ext <;> simp
  unfold g
  have : Continuous (fun x : ℝ × ℝ => (⟨x.1, x.2⟩ : ℂ)) := by rw [hc]; fun_prop
  exact ((Polynomial.continuous _).comp this).norm.pow 2

theorem g_zero (p : Polynomial ℤ) (x : ℝ × ℝ) : g p x = 0 ↔ root p x := by
  unfold g root
  rw [pow_eq_zero_iff two_ne_zero, norm_eq_zero]

theorem g_rat (p : Polynomial ℤ) (u v : ℚ) :
    g p ((u : ℝ), (v : ℝ)) = (((qEval p u v).re ^ 2 + (qEval p u v).im ^ 2 : ℚ) : ℝ) := by
  have h1 : φ (qEval p u v) = (p.map (Int.castRingHom ℂ)).eval (⟨(u : ℝ), (v : ℝ)⟩ : ℂ) := by
    unfold qEval
    rw [Polynomial.hom_eval₂, Polynomial.eval_map]
    congr 1
    · exact RingHom.ext_int _ _
    · apply Complex.ext <;> simp [φ]
  unfold g
  simp only
  rw [← h1, Complex.sq_norm, Complex.normSq_apply, φ_re, φ_im]
  push_cast
  ring

theorem key (p : Polynomial ℤ) (a b r : ℚ) :
    test p a b r ↔ ∃ x : ℝ × ℝ, root p x ∧ dist x ((a : ℝ), (b : ℝ)) < r := by
  constructor
  · rintro ⟨s, hs0, hsr, hε⟩
    by_contra hno
    push Not at hno
    have hK := isCompact_closedBall (((a : ℝ), (b : ℝ)) : ℝ × ℝ) (s : ℝ)
    have hne : (Metric.closedBall (((a : ℝ), (b : ℝ)) : ℝ × ℝ) (s : ℝ)).Nonempty :=
      Metric.nonempty_closedBall.mpr (by exact_mod_cast hs0.le)
    obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hne (g_cont p).continuousOn
    have hpos : 0 < g p x0 := by
      rcases (show 0 ≤ g p x0 by unfold g; positivity).lt_or_eq with h | h
      · exact h
      · exfalso
        have hr := (g_zero p x0).mp h.symm
        have h1 := hno x0 hr
        have h2 : dist x0 ((a : ℝ), (b : ℝ)) ≤ s := hx0
        have : (s : ℝ) < r := by exact_mod_cast hsr
        linarith
    obtain ⟨ε, hε0, hεg⟩ := exists_rat_btwn hpos
    obtain ⟨u, v, huv, hval⟩ := hε ε (by exact_mod_cast hε0)
    have hmem : ((u : ℝ), (v : ℝ)) ∈ Metric.closedBall (((a : ℝ), (b : ℝ)) : ℝ × ℝ) (s : ℝ) := by
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have : ((max |u - a| |v - b| : ℚ) : ℝ) < s := by exact_mod_cast huv
      push_cast at this
      exact this.le
    have h1 := hmin hmem
    have h2 : g p ((u : ℝ), (v : ℝ)) < ε := by
      rw [g_rat]; exact_mod_cast hval
    have h1' : g p x0 ≤ g p ((u : ℝ), (v : ℝ)) := h1
    linarith
  · rintro ⟨x, hx, hd⟩
    obtain ⟨s, hds, hsr⟩ := exists_rat_btwn hd
    have hs0 : (0 : ℝ) < s := lt_of_le_of_lt dist_nonneg hds
    refine ⟨s, by exact_mod_cast hs0, by exact_mod_cast hsr, fun ε hε => ?_⟩
    have hcont := (g_cont p).continuousAt (x := x)
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hδg⟩ := hcont ε (by exact_mod_cast hε)
    set η := min δ (s - dist x ((a : ℝ), (b : ℝ))) with hη
    have hη0 : 0 < η := lt_min hδ (by linarith)
    obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (show x.1 - η < x.1 + η by linarith)
    obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn (show x.2 - η < x.2 + η by linarith)
    have hdx : dist ((u : ℝ), (v : ℝ)) x < η := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, abs_lt]
      constructor <;> constructor <;> simp only <;> linarith
    refine ⟨u, v, ?_, ?_⟩
    · have h1 : dist ((u : ℝ), (v : ℝ)) ((a : ℝ), (b : ℝ)) < s := by
        calc dist ((u : ℝ), (v : ℝ)) ((a : ℝ), (b : ℝ))
            ≤ dist ((u : ℝ), (v : ℝ)) x + dist x ((a : ℝ), (b : ℝ)) := dist_triangle _ _ _
          _ < η + dist x ((a : ℝ), (b : ℝ)) := by linarith
          _ ≤ s := by have := min_le_right δ (s - dist x ((a : ℝ), (b : ℝ))); linarith
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h1
      have : ((max |u - a| |v - b| : ℚ) : ℝ) < s := by push_cast; exact h1
      exact_mod_cast this
    · have h1 := hδg (lt_of_lt_of_le hdx (min_le_left _ _))
      have h0 : g p x = 0 := (g_zero p x).mpr hx
      rw [h0, Real.dist_eq, sub_zero, g_rat] at h1
      have h2 := le_abs_self ((((qEval p u v).re ^ 2 + (qEval p u v).im ^ 2 : ℚ) : ℝ))
      have h3 : ((((qEval p u v).re ^ 2 + (qEval p u v).im ^ 2 : ℚ) : ℝ)) < ε := by linarith
      exact_mod_cast h3

end OMA.P_mo_89077

open OMA.S_mo_89077 OMA.P_mo_89077 in
theorem OMA.solution : type_of% @OMA.S_mo_89077.main := by
  intro S q
  constructor
  · intro h a b r ht
    obtain ⟨x, hx, hd⟩ := (key q a b r).mp ht
    have hcl := h hx
    rw [Metric.mem_closure_iff] at hcl
    obtain ⟨y, ⟨p, hp, hy⟩, hxy⟩ := hcl (r - dist x ((a : ℝ), (b : ℝ))) (by linarith)
    refine ⟨p, hp, (key p a b r).mpr ⟨y, hy, ?_⟩⟩
    calc dist y ((a : ℝ), (b : ℝ)) ≤ dist y x + dist x ((a : ℝ), (b : ℝ)) := dist_triangle _ _ _
      _ < (r - dist x ((a : ℝ), (b : ℝ))) + dist x ((a : ℝ), (b : ℝ)) := by
          rw [dist_comm]; linarith
      _ = r := by ring
  · intro h x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by linarith)
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x.1 - r < x.1 + r by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show x.2 - r < x.2 + r by linarith)
    have hxd : dist x ((a : ℝ), (b : ℝ)) < r := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, abs_lt]
      constructor <;> constructor <;> simp only <;> linarith
    obtain ⟨p, hp, hpt⟩ := h a b r ((key q a b r).mpr ⟨x, hx, hxd⟩)
    obtain ⟨y, hy, hyd⟩ := (key p a b r).mp hpt
    refine ⟨y, ⟨p, hp, hy⟩, ?_⟩
    calc dist x y ≤ dist x ((a : ℝ), (b : ℝ)) + dist ((a : ℝ), (b : ℝ)) y := dist_triangle _ _ _
      _ < r + r := by rw [dist_comm ((a : ℝ), (b : ℝ)) y]; linarith
      _ < ε := by linarith
