import OMAStatements.S_mo_144604
import Mathlib

namespace OMA.Helper
open OMA.S_mo_144604

instance grpInst (G : Grp) : Group G.carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.inv_mul

theorem mul_def (G : Grp) (a b : G.carrier) : G.mul a b = a * b := rfl
theorem one_def (G : Grp) : G.one = (1 : G.carrier) := rfl
theorem inv_def (G : Grp) (a : G.carrier) : G.inv a = a⁻¹ := rfl
theorem comm_def (G : Grp) (a b : G.carrier) : comm G a b = a * b * (a⁻¹ * b⁻¹) := rfl

theorem hom_mul {G H : Grp} (f : GrpHom G H) (a b : G.carrier) :
    f.fn (a * b) = f.fn a * f.fn b := f.map_mul a b
theorem hom_one {G H : Grp} (f : GrpHom G H) : f.fn 1 = 1 := f.map_one
theorem hom_inv {G H : Grp} (f : GrpHom G H) (a : G.carrier) : f.fn a⁻¹ = (f.fn a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← hom_mul, inv_mul_cancel, hom_one]

theorem GrpHom.ext' {G H : Grp} (f g : GrpHom G H) (h : ∀ a, f.fn a = g.fn a) : f = g := by
  cases f; cases g; simp only [GrpHom.mk.injEq]; funext a; exact h a

theorem LS.ext' {E : ThetaExtension} {S : SubgroupOf E.K} (s t : LevelSplitting E S)
    (h : ∀ a, s.lift.fn a = t.lift.fn a) : s = t := by
  cases s; cases t; simp only [LevelSplitting.mk.injEq]; exact GrpHom.ext' _ _ h

theorem central (E : ThetaExtension) (a : E.U.carrier) (k : E.G.carrier) :
    E.iota.fn a * k = k * E.iota.fn a := E.iota_central a k

theorem kcomm (E : ThetaExtension) (x y : E.K.carrier) : x * y * (x⁻¹ * y⁻¹) = 1 := by
  have := E.K_comm x⁻¹ y⁻¹
  rw [mul_def, mul_def] at this
  rw [this]; group

theorem pi_comm (E : ThetaExtension) (g h : E.G.carrier) :
    E.pi.fn (g*h*(g⁻¹*h⁻¹)) = E.K.one := by
  rw [hom_mul, hom_mul, hom_mul, hom_inv, hom_inv]
  exact kcomm E _ _

theorem decomp (E : ThetaExtension) (g g' : E.G.carrier) (h : E.pi.fn g = E.pi.fn g') :
    ∃ a : E.U.carrier, g = g' * E.iota.fn a := by
  have hk : E.pi.fn (g'⁻¹ * g) = E.K.one := by
    rw [hom_mul, hom_inv, h, inv_mul_cancel]; rfl
  refine ⟨E.kerLift _ hk, ?_⟩
  rw [E.iota_kerLift]; group

theorem comm_central {G : Type*} [Group G] (g h z w : G) (hz : ∀ k, z*k = k*z)
    (hw : ∀ k, w*k = k*w) :
    g*z*(h*w)*((g*z)⁻¹*(h*w)⁻¹) = g*h*(g⁻¹*h⁻¹) := by
  calc g*z*(h*w)*((g*z)⁻¹*(h*w)⁻¹)
      = g*(z*(h*w))*(z⁻¹*g⁻¹*(w⁻¹*h⁻¹)) := by group
    _ = g*((h*w)*z)*(z⁻¹*g⁻¹*(w⁻¹*h⁻¹)) := by rw [hz (h*w)]
    _ = g*h*(w*g⁻¹)*(w⁻¹*h⁻¹) := by group
    _ = g*h*(g⁻¹*w)*(w⁻¹*h⁻¹) := by rw [hw g⁻¹]
    _ = g*h*(g⁻¹*h⁻¹) := by group

theorem comm_lift (E : ThetaExtension) (g g' h h' : E.G.carrier)
    (hg : E.pi.fn g = E.pi.fn g') (hh : E.pi.fn h = E.pi.fn h') :
    g*h*(g⁻¹*h⁻¹) = g'*h'*(g'⁻¹*h'⁻¹) := by
  obtain ⟨a, rfl⟩ := decomp E g g' hg
  obtain ⟨b, rfl⟩ := decomp E h h' hh
  exact comm_central _ _ _ _ (central E a) (central E b)

theorem comm_mul_left {G : Type*} [Group G] (g1 g2 h c : G) (hc : ∀ k, c * k = k * c)
    (hdef : c = g2*h*(g2⁻¹*h⁻¹)) :
    g1*g2*h*((g1*g2)⁻¹*h⁻¹) = g1*h*(g1⁻¹*h⁻¹) * c := by
  have e1 : g2*h*g2⁻¹ = c*h := by rw [hdef]; group
  calc g1*g2*h*((g1*g2)⁻¹*h⁻¹) = g1*(g2*h*g2⁻¹)*g1⁻¹*h⁻¹ := by group
    _ = g1*(c*h)*g1⁻¹*h⁻¹ := by rw [e1]
    _ = (g1*c)*(h*g1⁻¹*h⁻¹) := by group
    _ = (c*g1)*(h*g1⁻¹*h⁻¹) := by rw [← hc g1]
    _ = c * (g1*h*(g1⁻¹*h⁻¹)) := by group
    _ = g1*h*(g1⁻¹*h⁻¹) * c := hc _

theorem part1 (E : ThetaExtension) :
      ∃ e : E.K.carrier → E.K.carrier → E.U.carrier,
        (∀ x y g h, E.pi.fn g = x → E.pi.fn h = y → E.iota.fn (e x y) = comm E.G g h) ∧
        (∀ x, e x x = E.U.one) ∧
        (∀ x y, e y x = E.U.inv (e x y)) ∧
        (∀ x1 x2 y, e (E.K.mul x1 x2) y = E.U.mul (e x1 y) (e x2 y)) ∧
        (∀ x y1 y2, e x (E.K.mul y1 y2) = E.U.mul (e x y1) (e x y2)) := by
  let e : E.K.carrier → E.K.carrier → E.U.carrier := fun x y =>
    E.kerLift _ (pi_comm E (E.sec x) (E.sec y))
  have key : ∀ x y g h, E.pi.fn g = x → E.pi.fn h = y →
      E.iota.fn (e x y) = g*h*(g⁻¹*h⁻¹) := by
    intro x y g h hg hh
    simp only [e]; rw [E.iota_kerLift]
    exact comm_lift E _ _ _ _ (by rw [E.pi_sec, hg]) (by rw [E.pi_sec, hh])
  have inj := E.iota_inj
  have h2 : ∀ x, e x x = 1 := by
    intro x
    apply inj
    rw [key x x (E.sec x) (E.sec x) (E.pi_sec x) (E.pi_sec x), hom_one]; group
  have h3 : ∀ x y, e y x = (e x y)⁻¹ := by
    intro x y
    apply inj
    rw [key y x (E.sec y) (E.sec x) (E.pi_sec y) (E.pi_sec x), hom_inv,
      key x y (E.sec x) (E.sec y) (E.pi_sec x) (E.pi_sec y)]; group
  have h4 : ∀ x1 x2 y, e (x1 * x2) y = e x1 y * e x2 y := by
    intro x1 x2 y
    apply inj
    rw [hom_mul, key _ _ (E.sec x1 * E.sec x2) (E.sec y)
        (by rw [hom_mul, E.pi_sec, E.pi_sec]) (E.pi_sec y),
      key x1 y _ _ (E.pi_sec x1) (E.pi_sec y)]
    exact comm_mul_left _ _ _ _ (central E _) (key x2 y _ _ (E.pi_sec x2) (E.pi_sec y))
  have h5 : ∀ x y1 y2, e x (y1 * y2) = e x y1 * e x y2 := by
    intro x y1 y2
    rw [h3 (y1*y2) x, h4 y1 y2 x, mul_inv_rev, ← h3, ← h3]
    exact E.U_comm _ _
  exact ⟨e, key, h2, h3, h4, h5⟩

theorem part2 (E : ThetaExtension) (S : SubgroupOf E.K) :
      (Nonempty (LevelSplitting E S) →
        ∀ (h1 h2 : S.H.carrier) (g1 g2 : E.G.carrier),
          E.pi.fn g1 = S.inc.fn h1 → E.pi.fn g2 = S.inc.fn h2 →
          comm E.G g1 g2 = E.G.one) ∧
      (∀ s0 : LevelSplitting E S,
        ∃ (twist : GrpHom S.H E.U → LevelSplitting E S)
          (untwist : LevelSplitting E S → GrpHom S.H E.U),
          (∀ χ, untwist (twist χ) = χ) ∧
          (∀ s, twist (untwist s) = s)) ∧
      (∀ (R : ThetaRep E) (s : LevelSplitting E S),
        ((∀ h v, R.act (s.lift.fn h) v = v) → ∀ v, IsDescendedSection R s v) ∧
        ((∃ χ : GrpHom S.H E.U,
            (∀ h v, R.act (s.lift.fn h) v = R.act (E.iota.fn (χ.fn h)) v) ∧
            (∃ h0, χ.fn h0 ≠ E.U.one)) →
          ∀ v, IsDescendedSection R s v → v = R.zero)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s⟩ h1 h2 g1 g2 hg1 hg2
    rw [comm_def, comm_lift E g1 (s.lift.fn h1) g2 (s.lift.fn h2)
      (by rw [hg1, s.pi_lift]) (by rw [hg2, s.pi_lift])]
    have hc : h1*h2*(h1⁻¹*h2⁻¹) = 1 := by
      apply S.inc_inj
      rw [hom_mul, hom_mul, hom_mul, hom_inv, hom_inv, hom_one]
      exact kcomm E _ _
    have : s.lift.fn h1 * s.lift.fn h2 * ((s.lift.fn h1)⁻¹ * (s.lift.fn h2)⁻¹)
        = s.lift.fn (h1*h2*(h1⁻¹*h2⁻¹)) := by
      rw [hom_mul, hom_mul, hom_mul, hom_inv, hom_inv]
    rw [this, hc, hom_one]; rfl
  · intro s0
    let twist : GrpHom S.H E.U → LevelSplitting E S := fun χ =>
      { lift := { fn := fun h => E.iota.fn (χ.fn h) * s0.lift.fn h
                  map_one := by
                    show E.iota.fn (χ.fn 1) * s0.lift.fn 1 = 1
                    rw [hom_one, hom_one, hom_one, one_mul]
                  map_mul := by
                    intro a b
                    show E.iota.fn (χ.fn (a*b)) * s0.lift.fn (a*b)
                      = (E.iota.fn (χ.fn a) * s0.lift.fn a) * (E.iota.fn (χ.fn b) * s0.lift.fn b)
                    simp only [hom_mul]
                    calc _ = E.iota.fn (χ.fn a) * (E.iota.fn (χ.fn b) * s0.lift.fn a)
                          * s0.lift.fn b := by group
                      _ = E.iota.fn (χ.fn a) * (s0.lift.fn a * E.iota.fn (χ.fn b))
                          * s0.lift.fn b := by rw [central E (χ.fn b) (s0.lift.fn a)]
                      _ = _ := by group }
        pi_lift := by
          intro h
          show E.pi.fn (E.iota.fn (χ.fn h) * s0.lift.fn h) = S.inc.fn h
          rw [hom_mul, E.pi_iota, s0.pi_lift, one_def, one_mul] }
    have hk : ∀ (s : LevelSplitting E S) h,
        E.pi.fn (s.lift.fn h * (s0.lift.fn h)⁻¹) = E.K.one := by
      intro s h; rw [hom_mul, hom_inv, s.pi_lift, s0.pi_lift, mul_inv_cancel]; rfl
    let untwist : LevelSplitting E S → GrpHom S.H E.U := fun s =>
      { fn := fun h => E.kerLift _ (hk s h)
        map_one := by
          apply E.iota_inj
          rw [E.iota_kerLift]
          simp only [one_def, hom_one, inv_one, mul_one]
        map_mul := by
          intro a b
          apply E.iota_inj
          rw [E.iota_kerLift]
          show _ = E.iota.fn (_ * _)
          rw [hom_mul, E.iota_kerLift, E.iota_kerLift]
          simp only [mul_def, hom_mul, mul_inv_rev]
          have hc : ∀ k, (s.lift.fn b * (s0.lift.fn b)⁻¹) * k
              = k * (s.lift.fn b * (s0.lift.fn b)⁻¹) := by
            rw [← E.iota_kerLift _ (hk s b)]; exact central E _
          calc _ = s.lift.fn a * ((s.lift.fn b * (s0.lift.fn b)⁻¹) * (s0.lift.fn a)⁻¹) := by
                group
            _ = s.lift.fn a * ((s0.lift.fn a)⁻¹ * (s.lift.fn b * (s0.lift.fn b)⁻¹)) := by
                rw [hc ((s0.lift.fn a)⁻¹)]
            _ = _ := by group }
    refine ⟨twist, untwist, ?_, ?_⟩
    · intro χ
      apply GrpHom.ext'
      intro a
      apply E.iota_inj
      rw [E.iota_kerLift]
      show E.iota.fn (χ.fn a) * s0.lift.fn a * (s0.lift.fn a)⁻¹ = E.iota.fn (χ.fn a)
      group
    · intro s
      apply LS.ext'
      intro a
      show E.iota.fn (E.kerLift _ (hk s a)) * s0.lift.fn a = s.lift.fn a
      rw [E.iota_kerLift]; group
  · intro R s
    refine ⟨fun h v h' => h h' v, ?_⟩
    rintro ⟨χ, hχ, h0, hne⟩ v hv
    have := hv h0
    rw [hχ] at this
    exact R.scalar_free _ v this hne

abbrev addGrp (A : Type) [AddCommGroup A] : Grp :=
  ⟨A, 0, (· + ·), (- ·), add_assoc, zero_add, add_zero, neg_add_cancel, add_neg_cancel⟩

def tw (b : ZMod 2) : ZMod 4 := if b = 0 then 0 else 2
def cst (a : ZMod 4) : ZMod 2 := if a = 0 ∨ a = 2 then 0 else 1
def iotaF (u : ZMod 2) : ZMod 4 × ZMod 2 := (tw u, 0)
def piF (g : ZMod 4 × ZMod 2) : ZMod 2 × ZMod 2 := (cst g.1, g.2)
def klF (g : ZMod 4 × ZMod 2) : ZMod 2 := if g = 0 then 0 else 1
def secF (x : ZMod 2 × ZMod 2) : ZMod 4 × ZMod 2 := (if x.1 = 0 then 0 else 1, x.2)
def actF (g : ZMod 4 × ZMod 2) (v : Option (Bool × ZMod 4)) : Option (Bool × ZMod 4) :=
  v.map (fun p => (p.1, p.2 + g.1 + (if p.1 then tw g.2 else 0)))
def actG (g : ZMod 4 × ZMod 2) (v : Option (ZMod 4)) : Option (ZMod 4) := v.map (· + g.1)

abbrev EE : ThetaExtension where
  U := addGrp (ZMod 2)
  G := addGrp (ZMod 4 × ZMod 2)
  K := addGrp (ZMod 2 × ZMod 2)
  U_comm := add_comm
  K_comm := add_comm
  iota := ⟨iotaF, by decide, by decide⟩
  pi := ⟨piF, by decide, by decide⟩
  iota_inj := by decide
  iota_central := fun _ _ => add_comm _ _
  pi_iota := by decide
  kerLift := fun g _ => klF g
  iota_kerLift := by decide
  sec := secF
  pi_sec := by decide

abbrev Sfull : SubgroupOf EE.K := ⟨EE.K, ⟨id, rfl, fun _ _ => rfl⟩, fun _ _ h => h⟩
abbrev Siso : SubgroupOf EE.K :=
  ⟨addGrp (ZMod 2), ⟨fun h => ((0 : ZMod 2), h), by decide, by decide⟩, by decide⟩
abbrev s0 : LevelSplitting EE Siso :=
  ⟨⟨fun h => ((0 : ZMod 4), h), by decide, by decide⟩, by decide⟩
abbrev s1 : LevelSplitting EE Siso :=
  ⟨⟨fun h => (tw h, h), by decide, by decide⟩, by decide⟩
abbrev R2 : ThetaRep EE :=
  ⟨Option (Bool × ZMod 4), none, actF, by decide, by decide, by decide, by decide⟩
abbrev R1 : ThetaRep EE :=
  ⟨Option (ZMod 4), none, actG, by decide, by decide, by decide, by decide⟩

theorem nosplit : ¬ Nonempty (LevelSplitting EE Sfull) := by
  rintro ⟨s⟩
  have h1 := s.pi_lift ((1, 0) : ZMod 2 × ZMod 2)
  have h2 := s.lift.map_mul ((1, 0) : ZMod 2 × ZMod 2) (1, 0)
  have h3 := s.lift.map_one
  have key : ∀ g : ZMod 4 × ZMod 2, piF g = (1, 0) → g + g ≠ 0 := by decide
  have h4 : Sfull.H.mul ((1, 0) : ZMod 2 × ZMod 2) (1, 0) = Sfull.H.one := by decide
  rw [h4, h3] at h2
  exact key _ h1 h2.symm

theorem part3 : (∃ (E : ThetaExtension) (Sfull Siso : SubgroupOf E.K)
       (R2 : ThetaRep E) (s0 s1 : LevelSplitting E Siso) (v0 v1 : R2.V),
      (¬ Nonempty (LevelSplitting E Sfull)) ∧
      (∃ h, s0.lift.fn h ≠ s1.lift.fn h) ∧
      v0 ≠ R2.zero ∧ v1 ≠ R2.zero ∧
      IsDescendedSection R2 s0 v0 ∧ ¬ IsDescendedSection R2 s1 v0 ∧
      IsDescendedSection R2 s1 v1 ∧ ¬ IsDescendedSection R2 s0 v1) :=
  ⟨EE, Sfull, Siso, R2, s0, s1, some (false, 0), some (true, 0), nosplit,
    ⟨(1 : ZMod 2), by decide⟩, by decide, by decide,
    by unfold IsDescendedSection; decide, by unfold IsDescendedSection; decide,
    by unfold IsDescendedSection; decide, by unfold IsDescendedSection; decide⟩

theorem part3b : (∃ (Eab : ThetaExtension) (Sab : SubgroupOf Eab.K)
       (R1 : ThetaRep Eab) (sTriv sChar : LevelSplitting Eab Sab) (w : R1.V),
      w ≠ R1.zero ∧
      (∀ x, IsDescendedSection R1 sTriv x) ∧
      (∀ x, IsDescendedSection R1 sChar x → x = R1.zero)) :=
  ⟨EE, Siso, R1, s0, s1, some 0, by decide,
    by unfold IsDescendedSection; decide, by unfold IsDescendedSection; decide⟩

end OMA.Helper

theorem OMA.solution : type_of% @OMA.S_mo_144604.main :=
  ⟨OMA.Helper.part1, fun E S => OMA.Helper.part2 E S, OMA.Helper.part3, OMA.Helper.part3b⟩
