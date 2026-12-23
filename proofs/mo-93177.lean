import OMAStatements.S_mo_93177
import Mathlib

open OMA.S_mo_93177

theorem OMA.solution : type_of% @OMA.S_mo_93177.main := by
  intro W M _ _ _ p s t F V L hs h
  obtain ⟨sa, sm, ta, tm, st, ts, sp⟩ := hs
  obtain ⟨⟨fa, fs, va, vs, fv, vf, free⟩, ⟨lz, la, ls⟩, gen, inter⟩ := h
  have tp : t p = p := (congrArg t sp).symm.trans (ts p)
  have sz : s 0 = 0 := by
    suffices h : s 0 + s 0 = s 0 + 0 from add_left_cancel h
    rw [← sa, add_zero, add_zero]
  have pc : Function.Injective (fun x : M => p • x) := by
    intro x y e
    apply sub_eq_zero.mp
    apply free
    rw [smul_sub, sub_eq_zero]
    exact e
  have fi : Function.Injective F := by
    intro x y e
    apply pc
    exact (vf x).symm.trans ((congrArg V e).trans (vf y))
  have vi : Function.Injective V := by
    intro x y e
    apply pc
    exact (fv x).symm.trans ((congrArg F e).trans (fv y))
  have df (φ : M → W) (u : IsWLinear W φ) : IsWLinear W (dualF s V φ) := by
    constructor
    · intro x y
      simp only [dualF, va, u.1, sa]
    · intro a x
      simp only [dualF, vs, u.2, smul_eq_mul, sm, st]
  have dv (φ : M → W) (u : IsWLinear W φ) : IsWLinear W (dualV t F φ) := by
    constructor
    · intro x y
      simp only [dualV, fa, u.1, ta]
    · intro a x
      simp only [dualV, fs, u.2, smul_eq_mul, tm, ts]
  have comp (φ : M → W) (u : IsWLinear W φ) (x : M) :
      dualF s V (dualV t F φ) x = p * φ x := by
    simp only [dualF, dualV, st, fv, u.2, smul_eq_mul]
  refine ⟨⟨?_, ?_⟩, ⟨fun _ _ e => fi e, fun _ _ e => vi e, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro φ u
    refine ⟨df φ u, dv φ u, fun a x => sm a _, fun a x => tm a _, comp φ u, ?_⟩
    intro x
    simp only [dualV, dualF, ts, vf, u.2, smul_eq_mul]
  · exact fun φ ψ x => ⟨sa _ _, ta _ _⟩
  · intro l m hl e
    obtain ⟨k, hk, ek⟩ := inter l m hl (vi (e.trans (vf m).symm))
    exact ⟨k, hk, by rw [ek, vs, tp]⟩
  · intro φ u
    exact ⟨dualV t F φ, dv φ u.1, fun x => (comp φ u.1 x).symm⟩
  · intro ψ φ u w e
    choose b c hb hc using gen
    let η := fun x => s (φ (c x))
    have value (x l y : M) (hl : L l) (hx : x = l + F y) : η x = s (φ y) := by
      have hd : L (l - b x) := by
        simpa only [neg_one_smul, sub_eq_add_neg] using
          la l _ hl (ls (-1) _ (hb x))
      have he : l - b x = F (c x - y) := by
        suffices h : l - b x + (b x + F y) = F (c x - y) + (b x + F y) from add_right_cancel h
        calc
          _ = l + F y := by abel
          _ = b x + F (c x) := hx.symm.trans (hc x)
          _ = _ := by
            have hh := fa (c x - y) y
            rw [sub_add_cancel] at hh
            rw [hh]
            abel
      obtain ⟨k, hk, ek⟩ := inter _ _ hd he
      have hy : c x = V k + y :=
        sub_eq_iff_eq_add.mp (fi (he.symm.trans (ek.trans (fv k).symm)))
      unfold η
      rw [hy, w.1, sa]
      have hz : s (φ (V k)) = 0 := (e k).symm.trans (u.2 k hk)
      rw [hz, zero_add]
    refine ⟨η, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro x y
      rw [value (x + y) _ _ (la _ _ (hb x) (hb y))
        (show x + y = (b x + b y) + F (c x + c y) by
          rw [fa, add_add_add_comm, ← hc, ← hc]), w.1, sa]
    · intro a x
      rw [value (a • x) _ (t a • c x) (ls a _ (hb x))
        (by rw [fs, st, ← smul_add, ← hc]), w.2, smul_eq_mul, sm, st]
      rfl
    · intro l hl
      have fz : F 0 = 0 := by simpa [sz] using fs 0 (0 : M)
      rw [value l l 0 hl (by rw [fz, add_zero])]
      have wz : φ 0 = 0 := by simpa using w.2 0 (0 : M)
      rw [wz, sz]
    · intro x
      have lin : η (p • x) = p * η x := by
        rw [value (p • x) _ (t p • c x) (ls p _ (hb x))
          (by rw [fs, st, ← smul_add, ← hc]), w.2, smul_eq_mul, sm, st]
      rw [← lin, value _ 0 (V x) lz (by rw [fv, zero_add])]
      exact e x
  · intro π u rangeπ fixπ χ w
    choose g hg eg using rangeπ
    have vg (x : M) : V (g x) = π x := (eg x).symm
    let φ := fun x => t (χ (g x))
    have lin : IsWLinear W φ := by
      constructor
      · intro x y
        have hxy : g (x + y) = g x + g y := by
          apply vi
          rw [vg, va, vg, vg, u.1]
        unfold φ
        rw [hxy, w.1, ta]
      · intro a x
        have hax : g (a • x) = s a • g x := by
          apply vi
          rw [vg, vs, ts, vg, u.2]
        unfold φ
        rw [hax, w.2, smul_eq_mul, tm, ts, smul_eq_mul]
    have d := df φ lin
    refine ⟨fun x => χ x - dualF s V φ x, φ, ⟨⟨?_, ?_⟩, ?_⟩, lin, ?_⟩
    · intro x y
      simp only [w.1, d.1]
      abel
    · intro a x
      simp only [w.2, d.2, smul_sub]
    · intro l hl
      have gl : g (V l) = l := vi ((vg _).trans (fixπ l hl))
      simp only [dualF, φ, gl, st, sub_self]
    · intro x
      exact (sub_add_cancel _ _).symm
  · intro N _ _ G U K f h
    obtain ⟨u, ef, ev, el⟩ := h
    have pull (φ : N → W) (w : IsWLinear W φ) : IsWLinear W (dualMap f φ) :=
      ⟨fun x y => by simp only [dualMap, u.1, w.1],
       fun a x => by simp only [dualMap, u.2, w.2]⟩
    exact ⟨fun φ w => ⟨pull φ w, fun x => by simp only [dualMap, dualF, ev],
      fun x => by simp only [dualMap, dualV, ef]⟩,
      fun φ w => ⟨pull φ w.1, fun l hl => w.2 _ (el l hl)⟩⟩
  · exact fun x φ => ⟨(st _).symm, (ts _).symm⟩
  · exact fun l hl φ u => u.2 l hl
