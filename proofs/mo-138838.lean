import OMAStatements.S_mo_138838

/-!
# The B-field as a class in H^2 with coefficients in R/Z: the torus case

Source: https://mathoverflow.net/questions/138838
Credit: @Kay0k1
-/

open OMA.S_mo_138838

private structure BExt (d : ℕ) (c : Lattice d → Lattice d → UnitAddCircle)
    (hc : IsCocycle c) (hs : ∀ x y, c x y = c y x) where
  a : UnitAddCircle
  x : Lattice d

section
variable {d : ℕ} {c : Lattice d → Lattice d → UnitAddCircle} {hc : IsCocycle c}
  {hs : ∀ x y, c x y = c y x}

private lemma c_zero_left (hc : IsCocycle c) (z : Lattice d) : c 0 z = c 0 0 := by
  have h := hc 0 0 z
  simp only [zero_add] at h
  exact (add_right_cancel h).symm

private instance : Add (BExt d c hc hs) := ⟨fun p q => ⟨p.a + q.a + c p.x q.x, p.x + q.x⟩⟩
private instance : Zero (BExt d c hc hs) := ⟨⟨-c 0 0, 0⟩⟩
private instance : Neg (BExt d c hc hs) := ⟨fun p => ⟨-p.a - c (-p.x) p.x - c 0 0, -p.x⟩⟩

private lemma add_def (p q : BExt d c hc hs) : p + q = ⟨p.a + q.a + c p.x q.x, p.x + q.x⟩ := rfl
private lemma zero_def : (0 : BExt d c hc hs) = ⟨-c 0 0, 0⟩ := rfl
private lemma neg_def (p : BExt d c hc hs) : -p = ⟨-p.a - c (-p.x) p.x - c 0 0, -p.x⟩ := rfl

private instance : AddCommGroup (BExt d c hc hs) := by
  refine { AddGroup.ofLeftAxioms (G := BExt d c hc hs) ?_ ?_ ?_ with add_comm := ?_ }
  · intro p q r
    simp only [add_def, BExt.mk.injEq]
    refine ⟨?_, add_assoc _ _ _⟩
    have h := hc p.x q.x r.x
    calc p.a + q.a + c p.x q.x + r.a + c (p.x + q.x) r.x
        = p.a + q.a + r.a + (c p.x q.x + c (p.x + q.x) r.x) := by abel
      _ = p.a + q.a + r.a + (c q.x r.x + c p.x (q.x + r.x)) := by rw [h]
      _ = p.a + (q.a + r.a + c q.x r.x) + c p.x (q.x + r.x) := by abel
  · intro p
    obtain ⟨a, x⟩ := p
    simp only [zero_def, add_def, BExt.mk.injEq, zero_add, and_true]
    rw [c_zero_left hc x]
    abel
  · intro p
    simp only [neg_def, add_def, zero_def, BExt.mk.injEq, neg_add_cancel, and_true]
    abel
  · intro p q
    simp only [add_def, BExt.mk.injEq]
    exact ⟨by rw [hs p.x q.x]; abel, add_comm _ _⟩

private lemma coboundary_of_symm (hc : IsCocycle c) (hs : ∀ x y, c x y = c y x) :
    IsCoboundary c := by
  let π : BExt d c hc hs →+ Lattice d :=
    AddMonoidHom.mk' (fun p => p.x) (fun _ _ => rfl)
  have hπ : Function.Surjective π.toIntLinearMap := fun x => ⟨⟨0, x⟩, rfl⟩
  obtain ⟨s, hsec⟩ := Module.projective_lifting_property π.toIntLinearMap LinearMap.id hπ
  have hx : ∀ x, (s x).x = x := fun x => LinearMap.congr_fun hsec x
  refine ⟨fun x => -(s x).a, fun x y => ?_⟩
  have h := congrArg BExt.a (map_add s x y)
  rw [add_def] at h
  simp only [hx] at h
  show c x y = -(s x).a + -(s y).a - -(s (x + y)).a
  rw [h]
  abel

end

private lemma beta_left {d : ℕ} {c : Lattice d → Lattice d → UnitAddCircle} (hc : IsCocycle c)
    (x y z : Lattice d) :
    c (x + y) z - c z (x + y) = (c x z - c z x) + (c y z - c z y) := by
  have h1 := hc x y z
  have h2 := hc z x y
  have h3 := hc x z y
  rw [add_comm z x] at h2
  rw [add_comm z y] at h3
  have e1 : c (x + y) z = c y z + c x (y + z) - c x y := by rw [← h1]; abel
  have e2 : c z (x + y) = c z x + c (x + z) y - c x y := by rw [h2]; abel
  have e3 : c x (y + z) = c x z + c (x + z) y - c z y := by rw [h3]; abel
  rw [e1, e2, e3]
  abel

private lemma exists_cocycle {d : ℕ} (β : Lattice d →+ Lattice d →+ UnitAddCircle)
    (halt : ∀ x, β x x = 0) :
    ∃ c : Lattice d → Lattice d → UnitAddCircle, IsCocycle c ∧
      ∀ x y, c x y - c y x = β x y := by
  let e : Fin d → Lattice d := fun i => Pi.single i 1
  let c : Lattice d → Lattice d → UnitAddCircle := fun x y =>
    ∑ i, ∑ j, if i < j then (x i * y j) • β (e i) (e j) else 0
  have hl : ∀ x y z, c (x + y) z = c x z + c y z := by
    intro x y z
    simp only [c, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split
    · rw [Pi.add_apply, add_mul, add_smul]
    · rw [add_zero]
  have hr : ∀ x y z, c x (y + z) = c x y + c x z := by
    intro x y z
    simp only [c, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split
    · rw [Pi.add_apply, mul_add, add_smul]
    · rw [add_zero]
  refine ⟨c, fun x y z => by rw [hl, hr]; abel, fun x y => ?_⟩
  have hanti : ∀ u v, β v u = -β u v := by
    intro u v
    have h := halt (u + v)
    simp only [map_add, AddMonoidHom.add_apply, halt, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hx : ∀ x : Lattice d, x = ∑ i, x i • e i := by
    intro x
    conv_lhs => rw [← Finset.univ_sum_single x]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [e, ← Pi.single_smul, smul_eq_mul, mul_one]
  have hβ : β x y = ∑ i, ∑ j, (x i * y j) • β (e i) (e j) := by
    conv_lhs => rw [hx x, hx y]
    simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_smul,
      Pi.smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have hyx : c y x = ∑ i, ∑ j, if j < i then -((x i * y j) • β (e i) (e j)) else 0 := by
    simp only [c]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split
    · rw [hanti (e i) (e j), smul_neg, mul_comm]
    · rfl
  rw [hyx, hβ]
  simp only [c, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · rw [if_pos h, if_neg (lt_asymm h), sub_zero]
  · subst h
    simp [halt]
  · rw [if_neg (lt_asymm h), if_pos h, zero_sub, neg_neg]

theorem OMA.solution : type_of% @OMA.S_mo_138838.main := by
  intro d
  have h2 : ∀ c : Lattice d → Lattice d → UnitAddCircle, IsCocycle c →
      (IsCoboundary c ↔ ∀ x y, c x y - c y x = 0) := by
    intro c hc
    constructor
    · rintro ⟨f, hf⟩ x y
      rw [hf x y, hf y x, add_comm x y, add_comm (f x)]
      exact sub_self _
    · intro h
      exact coboundary_of_symm hc (fun x y => sub_eq_zero.mp (h x y))
  refine ⟨?_, h2, exists_cocycle, ?_⟩
  · intro c hc
    refine ⟨fun x => sub_self _, beta_left hc, fun x y z => ?_⟩
    have h := congrArg Neg.neg (beta_left hc y z x)
    rw [neg_sub, neg_add, neg_sub, neg_sub] at h
    exact h
  · intro c hc
    have mul1 : ∀ a b ψ x, U c a (U c b ψ) x =
        (AddCircle.toCircle (c a b) : ℂ) * U c (a + b) ψ x := by
      intro a b ψ x
      simp only [U]
      rw [← mul_assoc, ← mul_assoc, ← Circle.coe_mul, ← Circle.coe_mul,
        ← AddCircle.toCircle_add, ← AddCircle.toCircle_add, hc x a b, add_assoc]
    have comm : ∀ a b ψ x, U c a (U c b ψ) x =
        (AddCircle.toCircle (c a b - c b a) : ℂ) * U c b (U c a ψ) x := by
      intro a b ψ x
      rw [mul1 a b, mul1 b a, add_comm b a, ← mul_assoc, ← Circle.coe_mul,
        ← AddCircle.toCircle_add, sub_add_cancel]
    refine ⟨mul1, comm, ?_⟩
    rw [h2 c hc]
    constructor
    · intro h a b ψ
      funext x
      rw [comm a b, h a b, AddCircle.toCircle_zero, Circle.coe_one, one_mul]
    · intro h a b
      have key := comm a b (fun _ => 1) 0
      rw [h a b] at key
      have hne : U c b (U c a (fun _ => 1)) 0 ≠ 0 := by
        simp only [U, mul_one]
        exact mul_ne_zero (Circle.coe_ne_zero _) (Circle.coe_ne_zero _)
      have h1 : (AddCircle.toCircle (c a b - c b a) : ℂ) = 1 :=
        (mul_eq_right₀ hne).mp key.symm
      apply AddCircle.injective_toCircle one_ne_zero
      rw [AddCircle.toCircle_zero]
      exact Circle.coe_eq_one.mp h1
