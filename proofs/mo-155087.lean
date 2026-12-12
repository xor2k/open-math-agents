import OMAStatements.S_mo_155087
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace OMA.Mo155087
open OMA.S_mo_155087

private def lower (p : ℕ) (g : SL2Z) : ℤ := g.c / (p : ℤ)

private theorem lower_spec {p : ℕ} {g : SL2Z} (h : InGamma0 p g) :
    g.c = (p : ℤ) * lower p g := by
  exact ((mul_comm _ _).trans (Int.ediv_mul_cancel h)).symm

private theorem dvd_form {p : ℕ} [NeZero p] (t : ℤ) :
    ((p * p : ℕ) : ℤ) ∣ (p : ℤ) * t ↔ (t : ZMod p) = 0 := by
  rw [Nat.cast_mul, mul_dvd_mul_iff_left (by exact_mod_cast (NeZero.ne p)),
    ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem det_mod {p : ℕ} {g : SL2Z} (h : InGamma0 p g) :
    (g.a : ZMod p) * (g.d : ZMod p) = 1 := by
  have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd g.c p).2 h
  have e := congrArg (fun z : ℤ => (z : ZMod p)) g.det_eq
  push_cast at e
  simpa [hc] using e

private theorem coset {p : ℕ} [NeZero p] {g : SL2Z} (h : InGamma0 p g) (x : ZMod p) :
    InGamma0 (p * p) (SL2Z.mul (SL2Z.inv (leftCosetRep p x)) g) ↔
      x * (g.a : ZMod p) + (lower p g : ZMod p) = 0 := by
  unfold InGamma0
  change ((p * p : ℕ) : ℤ) ∣ (- (-(p : ℤ) * (x.val : ℤ))) * g.a + 1 * g.c ↔ _
  rw [lower_spec h]
  rw [show (- (-(p : ℤ) * (x.val : ℤ))) * g.a + 1 * ((p : ℤ) * lower p g) =
      (p : ℤ) * ((x.val : ℤ) * g.a + lower p g) by ring, dvd_form]
  push_cast
  rw [ZMod.natCast_zmod_val]

private theorem part1 (p : ℕ) (hp : Nat.Prime p) :
    (∀ x : ZMod p, InGamma0 p (leftCosetRep p x)) ∧
    (∀ g : SL2Z, InGamma0 p g →
      ∃! x : ZMod p, InGamma0 (p * p) (SL2Z.mul (SL2Z.inv (leftCosetRep p x)) g)) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨fun x => ⟨-(x.val : ℤ), by change -(p : ℤ) * _ = _; ring⟩, ?_⟩
  intro g h
  have e := det_mod h
  refine ⟨-(lower p g : ZMod p) * (g.d : ZMod p), (coset h _).2 ?_, ?_⟩
  · linear_combination -(lower p g : ZMod p) * e
  · intro x hx
    have q := (coset h x).1 hx
    calc
      x = x * ((g.a : ZMod p) * (g.d : ZMod p)) := by rw [e, mul_one]
      _ = -(lower p g : ZMod p) * (g.d : ZMod p) := by
        rw [← mul_assoc, eq_neg_of_add_eq_zero_left q]

private noncomputable def affine {p : ℕ} (g : SL2Z) : AGL1 p := by
  classical
  exact if h : InGamma0 p g then
    let u : (ZMod p)ˣ := ⟨g.d, g.a, (mul_comm _ _).trans (det_mod h), det_mod h⟩
    ⟨u * u, -(lower p g : ZMod p) * (g.d : ZMod p)⟩
  else AGL1.one p

private theorem affine_scale {p : ℕ} {g : SL2Z} (h : InGamma0 p g) :
    ((affine (p := p) g).scale : ZMod p) = (g.d : ZMod p) * (g.d : ZMod p) := by
  simp [affine, h]

private theorem affine_shift {p : ℕ} {g : SL2Z} (h : InGamma0 p g) :
    (affine (p := p) g).shift = -(lower p g : ZMod p) * (g.d : ZMod p) := by
  simp [affine, h]

private theorem affine_ext {p : ℕ} {u v : AGL1 p}
    (hs : (u.scale : ZMod p) = v.scale) (ht : u.shift = v.shift) : u = v := by
  cases u
  cases v
  congr
  exact Units.ext hs

private theorem mul_mem {p : ℕ} {g h : SL2Z} (hg : InGamma0 p g) (hh : InGamma0 p h) :
    InGamma0 p (g.mul h) := by
  exact dvd_add (dvd_mul_of_dvd_left hg _) (dvd_mul_of_dvd_right hh _)

private theorem lower_mul {p : ℕ} [NeZero p] {g h : SL2Z}
    (hg : InGamma0 p g) (hh : InGamma0 p h) :
    lower p (g.mul h) = lower p g * h.a + g.d * lower p h := by
  apply mul_left_cancel₀ (a := (p : ℤ)) (by exact_mod_cast (NeZero.ne p))
  rw [← lower_spec (mul_mem hg hh)]
  change g.c * h.a + g.d * h.c = _
  rw [lower_spec hg, lower_spec hh]
  ring

private theorem d_mul_mod {p : ℕ} {g h : SL2Z} (hg : InGamma0 p g) :
    ((g.mul h).d : ZMod p) = (g.d : ZMod p) * (h.d : ZMod p) := by
  change ((g.c * h.b + g.d * h.d : ℤ) : ZMod p) = _
  push_cast
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd g.c p).2 hg, zero_mul, zero_add]

private theorem affine_mul {p : ℕ} [NeZero p] {g h : SL2Z}
    (hg : InGamma0 p g) (hh : InGamma0 p h) :
    affine (p := p) (g.mul h) = (affine (p := p) g).mul (affine (p := p) h) := by
  apply affine_ext
  · change _ = (↑((affine (p := p) g).scale * (affine (p := p) h).scale) : ZMod p)
    rw [Units.val_mul, affine_scale (mul_mem hg hh), affine_scale hg, affine_scale hh,
      d_mul_mod hg]
    ring
  · change _ = ((affine (p := p) g).scale : ZMod p) * (affine (p := p) h).shift +
      (affine (p := p) g).shift
    rw [affine_shift (mul_mem hg hh), affine_shift hg, affine_shift hh, affine_scale hg,
      d_mul_mod hg, lower_mul hg hh]
    push_cast
    have e := det_mod hh
    linear_combination -(lower p g : ZMod p) * (g.d : ZMod p) * e

private theorem rep_mem (p : ℕ) (x : ZMod p) : InGamma0 p (leftCosetRep p x) :=
  ⟨-(x.val : ℤ), by change -(p : ℤ) * _ = _; ring⟩

private theorem lower_rep {p : ℕ} [NeZero p] (x : ZMod p) :
    lower p (leftCosetRep p x) = -(x.val : ℤ) := by
  apply mul_left_cancel₀ (a := (p : ℤ)) (by exact_mod_cast (NeZero.ne p))
  rw [← lower_spec (rep_mem p x)]
  change -(p : ℤ) * (x.val : ℤ) = _
  ring

private theorem a_mul_rep {p : ℕ} (g : SL2Z) (x : ZMod p) :
    ((g.mul (leftCosetRep p x)).a : ZMod p) = g.a := by
  change ((g.a * 1 + g.b * (-(p : ℤ) * (x.val : ℤ)) : ℤ) : ZMod p) = _
  push_cast
  simp

private theorem affine_action {p : ℕ} [NeZero p] {g : SL2Z}
    (hg : InGamma0 p g) (x : ZMod p) :
    InGamma0 (p * p) (SL2Z.mul (SL2Z.inv (leftCosetRep p ((affine (p := p) g).act x)))
      (g.mul (leftCosetRep p x))) := by
  apply (coset (mul_mem hg (rep_mem p x)) _).2
  rw [AGL1.act, affine_scale hg, affine_shift hg, a_mul_rep, lower_mul hg (rep_mem p x),
    lower_rep]
  change ((g.d : ZMod p) * (g.d : ZMod p) * x + -(lower p g : ZMod p) * (g.d : ZMod p)) *
    (g.a : ZMod p) + ((lower p g * 1 + g.d * -(x.val : ℤ) : ℤ) : ZMod p) = 0
  push_cast
  rw [ZMod.natCast_zmod_val]
  linear_combination ((g.d : ZMod p) * x - (lower p g : ZMod p)) * det_mod hg

private theorem conj_mem {p : ℕ} [NeZero p] {g h : SL2Z}
    (hg : InGamma0 p g) (hh : InGamma0 p h) :
    InGamma0 (p * p) (h.inv.mul (g.mul h)) ↔
      (h.a : ZMod p) * ((lower p g : ZMod p) * (h.a : ZMod p) +
        ((g.d : ZMod p) - (g.a : ZMod p)) * (lower p h : ZMod p)) = 0 := by
  unfold InGamma0
  change ((p * p : ℕ) : ℤ) ∣ -h.c * (g.a * h.a + g.b * h.c) +
    h.a * (g.c * h.a + g.d * h.c) ↔ _
  rw [lower_spec hg, lower_spec hh, show
    -((p : ℤ) * lower p h) * (g.a * h.a + g.b * ((p : ℤ) * lower p h)) +
      h.a * ((p : ℤ) * lower p g * h.a + g.d * ((p : ℤ) * lower p h)) =
    (p : ℤ) * (-lower p h * (g.a * h.a + g.b * ((p : ℤ) * lower p h)) +
      h.a * (lower p g * h.a + g.d * lower p h)) by ring, dvd_form]
  push_cast
  simp only [ZMod.natCast_self, zero_mul, mul_zero, add_zero]
  constructor <;> intro he <;> linear_combination he

private theorem affine_kernel {p : ℕ} [Fact p.Prime] {g : SL2Z} (hg : InGamma0 p g) :
    affine (p := p) g = AGL1.one p ↔
      ∀ h : SL2Z, InGamma0 p h → InGamma0 (p * p) (h.inv.mul (g.mul h)) := by
  have e := det_mod hg
  have hd : (g.d : ZMod p) ≠ 0 := by
    intro hz
    simp [hz] at e
  have h1 : InGamma0 p SL2Z.one := dvd_zero _
  have l1 : lower p SL2Z.one = 0 := by simp [lower, SL2Z.one]
  constructor
  · intro he h hh
    have hs := congrArg (fun f : AGL1 p => (f.scale : ZMod p)) he
    have ht := congrArg (fun f : AGL1 p => f.shift) he
    change ((affine (p := p) g).scale : ZMod p) = 1 at hs
    change (affine (p := p) g).shift = 0 at ht
    rw [affine_scale hg] at hs
    rw [affine_shift hg] at ht
    have hc : (lower p g : ZMod p) = 0 := by simpa [hd] using ht
    have ha : (g.d : ZMod p) = g.a :=
      mul_right_cancel₀ hd (hs.trans e.symm)
    exact (conj_mem hg hh).2 (by simp [hc, ha])
  · intro he
    have hc := (conj_mem hg h1).1 (he _ h1)
    rw [l1] at hc
    change (↑(1 : ℤ) : ZMod p) * ((lower p g : ZMod p) * (↑(1 : ℤ) : ZMod p) +
      ((g.d : ZMod p) - (g.a : ZMod p)) * (↑(0 : ℤ) : ZMod p)) = 0 at hc
    simp at hc
    have ha := (conj_mem hg (rep_mem p (1 : ZMod p))).1 (he _ (rep_mem p 1))
    have hr : (lower p (leftCosetRep p (1 : ZMod p)) : ZMod p) = -1 := by
      rw [lower_rep]
      push_cast
      rw [ZMod.natCast_zmod_val]
    change (↑(1 : ℤ) : ZMod p) * ((lower p g : ZMod p) * (↑(1 : ℤ) : ZMod p) +
      ((g.d : ZMod p) - (g.a : ZMod p)) * (lower p (leftCosetRep p 1) : ZMod p)) = 0 at ha
    have hda : (g.d : ZMod p) = g.a := by
      symm
      simpa [hc, hr, sub_eq_zero] using ha
    apply affine_ext
    · change ((affine (p := p) g).scale : ZMod p) = 1
      rw [affine_scale hg]
      exact (congrArg (fun z : ZMod p => z * (g.d : ZMod p)) hda).trans e
    · change (affine (p := p) g).shift = 0
      simp [affine_shift hg, hc]
private theorem comm_scale {p : ℕ} (g h : AGL1 p) : (g.comm h).scale = 1 := by
  change (g.scale * h.scale) * (g.scale⁻¹ * h.scale⁻¹) = 1
  rw [mul_mul_mul_comm, mul_inv_cancel, mul_inv_cancel, one_mul]

private theorem comm_translation {p : ℕ} (g h : AGL1 p)
    (hg : g.scale = 1) (hh : h.scale = 1) : g.comm h = AGL1.one p := by
  apply affine_ext
  · rw [comm_scale]
    rfl
  · simp [AGL1.comm, AGL1.mul, AGL1.inv, AGL1.one, hg, hh]
    ring

private theorem affine_card (p : ℕ) [Fact p.Prime] :
    ∃ e : AGL1 p ≃ Fin (p * (p - 1)), Function.Bijective e := by
  classical
  let e : AGL1 p ≃ ZMod p × (ZMod p)ˣ :=
    ⟨fun g => (g.shift, g.scale), fun x => ⟨x.2, x.1⟩, by intro g; cases g; rfl,
      by intro x; cases x; rfl⟩
  let f := Fintype.equivFinOfCardEq (α := ZMod p × (ZMod p)ˣ)
    (by rw [Fintype.card_prod, ZMod.card, ZMod.card_units] :
      Fintype.card (ZMod p × (ZMod p)ˣ) = p * (p - 1))
  exact ⟨e.trans f, (e.trans f).bijective⟩

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def upper5 (t : ZMod 5) : SL2F5 := ⟨1, t, 0, 1, by simp⟩
private def lower5 (t : ZMod 5) : SL2F5 := ⟨1, 0, t, 1, by simp⟩
private def diagonal5 : SL2F5 := ⟨2, 0, 0, 3, by decide⟩

private theorem matrix_ext {g h : SL2F5}
    (ha : g.a = h.a) (hb : g.b = h.b) (hc : g.c = h.c) (hd : g.d = h.d) : g = h := by
  cases g
  cases h
  simp_all

private theorem upper_comm (t : ZMod 5) :
    diagonal5.comm (upper5 (2 * t)) = upper5 t := by
  have h : -(4 : ZMod 5) = 1 := by decide
  apply matrix_ext <;> simp [SL2F5.comm, SL2F5.mul, SL2F5.inv, diagonal5, upper5]
  · decide
  · linear_combination t * h
  · decide

private theorem lower_comm (t : ZMod 5) :
    diagonal5.comm (lower5 (2 * t)) = lower5 t := by
  have h : (6 : ZMod 5) = 1 := by decide
  apply matrix_ext <;> simp [SL2F5.comm, SL2F5.mul, SL2F5.inv, diagonal5, lower5]
  · decide
  · linear_combination t * h
  · decide

private theorem perfect5 (H : SL2F5 → Prop)
    (hc : ∀ g h : SL2F5, H (g.comm h))
    (hm : ∀ g h : SL2F5, H g → H h → H (g.mul h)) (g : SL2F5) : H g := by
  have hu (t : ZMod 5) : H (upper5 t) := upper_comm t ▸ hc _ _
  have hl (t : ZMod 5) : H (lower5 t) := lower_comm t ▸ hc _ _
  have step (k : SL2F5) (hk : k.c ≠ 0) : H k := by
    let x := (k.a - 1) / k.c
    let y := (k.d - 1) / k.c
    have hx : x * k.c = k.a - 1 := div_mul_cancel₀ _ hk
    have hy : k.c * y = k.d - 1 := (mul_comm _ _).trans (div_mul_cancel₀ _ hk)
    have hxa : 1 + x * k.c = k.a := by rw [hx]; ring
    have eq : ((upper5 x).mul (lower5 k.c)).mul (upper5 y) = k := by
      apply matrix_ext <;> simp [upper5, lower5, SL2F5.mul, hxa]
      · apply mul_right_cancel₀ hk
        linear_combination k.a * hy + hx + k.det_eq
      · rw [hy]
        ring
    exact eq ▸ hm _ _ (hm _ _ (hu x) (hl k.c)) (hu y)
  by_cases hg : g.c = 0
  · have ha : g.a ≠ 0 := by
      intro hz
      have e := g.det_eq
      simp [hg, hz] at e
    have hk : ((lower5 1).mul g).c ≠ 0 := by simpa [SL2F5.mul, lower5, hg] using ha
    have eq : (lower5 (-1)).mul ((lower5 1).mul g) = g := by
      apply matrix_ext <;> simp [SL2F5.mul, lower5]
    exact eq ▸ hm _ _ (hl (-1)) (step _ hk)
  · exact step g hg

private theorem genus (p : ℕ) (hp : Nat.Prime p) :
    genusX0Prime p = 0 ↔ p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13 := by
  constructor
  · intro h
    have hb : p < 25 := by
      unfold genusX0Prime at h
      split_ifs at h <;> omega
    interval_cases p <;> first | contradiction | decide
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide

end OMA.Mo155087

open OMA.S_mo_155087 OMA.Mo155087 in
theorem OMA.solution : type_of% @OMA.S_mo_155087.main := by
  refine ⟨part1, ?_, ?_, ?_, genus⟩
  · intro p hp
    let : Fact p.Prime := ⟨hp⟩
    refine ⟨affine, ?_, fun _ _ => affine_mul, fun _ => affine_action,
      fun _ => affine_kernel⟩
    have h : InGamma0 p SL2Z.one := dvd_zero _
    apply affine_ext
    · change ((affine (p := p) SL2Z.one).scale : ZMod p) = 1
      rw [affine_scale h]
      simp [SL2Z.one]
    · change (affine (p := p) SL2Z.one).shift = 0
      rw [affine_shift h]
      simp [lower, SL2Z.one]
  · intro p hp
    let : Fact p.Prime := ⟨hp⟩
    exact ⟨comm_scale, fun g h k l => comm_translation _ _ (comm_scale g h) (comm_scale k l),
      affine_card p⟩
  · refine ⟨⟨upper5 1, ?_⟩, perfect5⟩
    intro h
    have e := congrArg SL2F5.b h
    exact (by decide : (1 : ZMod 5) ≠ 0) e
