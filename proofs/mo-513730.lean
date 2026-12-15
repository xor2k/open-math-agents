import OMAStatements.S_mo_513730

namespace OMA.CMHelpers

open OMA.S_mo_513730

variable {G : Type} (M : CMGroup G)

private lemma inverse {x y : G} (h : M.mul x y = M.one) : M.inv x = y := by
  calc
    M.inv x = M.mul (M.inv x) (M.mul x y) := by rw [h, M.mul_one]
    _ = y := by rw [← M.mul_assoc, M.inv_mul_cancel, M.one_mul]

private lemma invInv (x : G) : M.inv (M.inv x) = x :=
  inverse M (M.inv_mul_cancel x)

private lemma invMul (x y : G) : M.inv (M.mul x y) = M.mul (M.inv y) (M.inv x) := by
  apply inverse
  rw [M.mul_assoc, ← M.mul_assoc y, M.mul_inv_cancel, M.one_mul, M.mul_inv_cancel]

private lemma leftInv {Φ : G → Prop} {g : G} (hg : reflexSubgroup G M Φ g) :
    reflexSubgroup G M Φ (M.inv g) := by
  intro x
  have h := hg (M.mul (M.inv g) x)
  rw [← M.mul_assoc, M.mul_inv_cancel, M.one_mul] at h
  exact h.symm

private lemma dual (Φ : G → Prop) (g : G) :
    rightStab G M (reflexType G M Φ) g ↔ reflexSubgroup G M Φ g := by
  constructor
  · intro hg x
    have h := hg (M.inv (M.mul g x))
    unfold reflexType at h
    rw [invInv, invMul M _ g, invInv, ← M.mul_assoc, M.inv_mul_cancel, M.one_mul] at h
    exact h.symm
  · intro hg x
    unfold reflexType
    rw [invMul]
    exact leftInv M hg (M.inv x)

private lemma double (Φ : G → Prop) (g : G) :
    reflexSubgroup G M (reflexType G M Φ) g ↔ rightStab G M Φ g := by
  have h := dual M (reflexType G M Φ) g
  have he : reflexType G M (reflexType G M Φ) = Φ := by
    funext x
    unfold reflexType
    rw [invInv]
  rw [he] at h
  exact h.symm

private lemma generalCase (G : Type) (M : CMGroup G) (H Φ : G → Prop)
    (hΦ : IsCMType G M H Φ) :
    IsCMType G M (reflexSubgroup G M Φ) (reflexType G M Φ) ∧
    IsPrimitive G M (reflexSubgroup G M Φ) (reflexType G M Φ) ∧
    (∀ g, reflexSubgroup G M (reflexType G M Φ) g ↔ rightStab G M Φ g) ∧
    (∀ g, reflexType G M (reflexType G M Φ) g ↔ Φ g) ∧
    (IsPrimitive G M H Φ ↔ ∀ g, reflexSubgroup G M (reflexType G M Φ) g ↔ H g) := by
  have hp := hΦ.2.2.2
  refine ⟨?_, dual M Φ, double M Φ, ?_, ?_⟩
  · refine ⟨⟨?_, ?_, fun _ ha => leftInv M ha⟩, ?_, ?_, ?_⟩
    · intro x
      rw [M.one_mul]
    · intro a b ha hb x
      rw [M.mul_assoc]
      exact (hb x).trans (ha _)
    · intro hc
      have h := hc M.one
      rcases hp M.one with ⟨ha | hb, hn⟩
      · exact hn ⟨ha, h.mp ha⟩
      · exact hn ⟨h.mpr hb, hb⟩
    · intro g h hg hh
      exact ((dual M Φ h).mpr hh g).mp hg
    · intro g
      unfold reflexType
      rw [invMul, inverse M M.conj_sq, ← M.conj_comm]
      exact hp (M.inv g)
  · intro g
    unfold reflexType
    rw [invInv]
  · exact ⟨fun h g => (double M Φ g).trans (h g),
           fun h g => (double M Φ g).symm.trans (h g)⟩

private lemma abelian (G : Type) (M : CMGroup G) (H Φ : G → Prop)
    (hc : ∀ a b, M.mul a b = M.mul b a)
    (_ : IsCMType G M H Φ) (hp : IsPrimitive G M H Φ) :
    ∀ g, reflexSubgroup G M Φ g ↔ H g := by
  intro g
  rw [← hp g]
  unfold reflexSubgroup rightStab
  simp only [hc g]

private lemma cyclic (Φ : Fin 4 → Prop)
    (hΦ : IsCMType (Fin 4) c4Group (fun g => g = 0) Φ) :
    IsPrimitive (Fin 4) c4Group (fun g => g = 0) Φ ∧
    (∀ g, reflexSubgroup (Fin 4) c4Group Φ g ↔ g = 0) := by
  have hc : ∀ a b : Fin 4, c4Group.mul a b = c4Group.mul b a := by
    intro a b
    apply Fin.ext
    exact congrArg (fun n => n % 4) (Nat.add_comm a.val b.val)
  have hn : ¬(Φ 0 ↔ Φ 2) := by
    intro h
    rcases hΦ.2.2.2 0 with ⟨ha | hb, hnot⟩
    · exact hnot ⟨ha, h.mp ha⟩
    · exact hnot ⟨h.mpr hb, hb⟩
  have hp : IsPrimitive (Fin 4) c4Group (fun g => g = 0) Φ := by
    intro g
    constructor
    · intro hg
      have cases4 : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by omega
      rcases cases4 with rfl | rfl | rfl | rfl
      · rfl
      · exact (hn ((hg 0).trans (hg 1))).elim
      · exact (hn (hg 0)).elim
      · exact (hn ((hg 0).trans (hg 3))).elim
    · rintro rfl x
      change Φ x ↔ Φ (c4Group.mul x c4Group.one)
      rw [c4Group.mul_one]
  exact ⟨hp, abelian _ _ _ _ hc hΦ hp⟩

private lemma encode {P Q : Prop} (h : (P ∨ Q) ∧ ¬(P ∧ Q)) :
    ∃ a : Bool, (P ↔ a = true) ∧ (Q ↔ (!a) = true) := by
  rcases h with ⟨hp | hq, hn⟩
  · exact ⟨true, ⟨fun _ => rfl, fun _ => hp⟩,
      ⟨fun hq => (hn ⟨hp, hq⟩).elim, fun h => by cases h⟩⟩
  · exact ⟨false, ⟨fun hp => (hn ⟨hp, hq⟩).elim, fun h => by cases h⟩,
      ⟨fun _ => rfl, fun _ => hq⟩⟩

private def vType (a b : Bool) : Bool × Bool → Bool
  | (false, false) => a
  | (true, false) => b
  | (false, true) => !b
  | (true, true) => !a

private lemma biquadratic (Φ : Bool × Bool → Prop)
    (hΦ : IsCMType (Bool × Bool) v4Group (fun g => g = (false, false)) Φ) :
    ¬ IsPrimitive (Bool × Bool) v4Group (fun g => g = (false, false)) Φ ∧
    ∃ h : Bool × Bool, h ≠ (false, false) ∧ reflexSubgroup (Bool × Bool) v4Group Φ h := by
  obtain ⟨a, h00, h11⟩ := encode (hΦ.2.2.2 (false, false))
  obtain ⟨b, h10, h01⟩ := encode (hΦ.2.2.2 (true, false))
  have he : Φ = fun x => vType a b x = true := by
    funext ⟨x, y⟩
    apply propext
    cases x <;> cases y
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  rw [he]
  unfold IsPrimitive rightStab reflexSubgroup
  simp only [Prod.forall, Prod.exists]
  cases a <;> cases b <;> decide

private def dType (a b : Bool) : D4 → Bool
  | .e | .s => a
  | .r | .rs => b
  | .r2 | .r2s => !a
  | .r3 | .r3s => !b

private instance decD4Forall (p : D4 → Prop) [DecidablePred p] :
    Decidable (∀ x, p x) :=
  decidable_of_iff (p .e ∧ p .r ∧ p .r2 ∧ p .r3 ∧ p .s ∧ p .rs ∧ p .r2s ∧ p .r3s) (by
    constructor
    · rintro ⟨he, hr, hr2, hr3, hs, hrs, hr2s, hr3s⟩ x
      cases x <;> assumption
    · exact fun h => ⟨h _, h _, h _, h _, h _, h _, h _, h _⟩)

private lemma dTable (a b : Bool) :
    IsPrimitive D4 d4Group (fun g => g = .e ∨ g = .s) (fun x => dType a b x = true) ∧
    ((∀ g, reflexSubgroup D4 d4Group (fun x => dType a b x = true) g ↔ (g = .e ∨ g = .rs)) ∨
     (∀ g, reflexSubgroup D4 d4Group (fun x => dType a b x = true) g ↔ (g = .e ∨ g = .r3s))) := by
  unfold IsPrimitive rightStab reflexSubgroup
  cases a <;> cases b <;> decide

private lemma dihedral (Φ : D4 → Prop)
    (hΦ : IsCMType D4 d4Group (fun g => g = .e ∨ g = .s) Φ) :
    IsPrimitive D4 d4Group (fun g => g = .e ∨ g = .s) Φ ∧
    ((∀ g, reflexSubgroup D4 d4Group Φ g ↔ (g = .e ∨ g = .rs)) ∨
     (∀ g, reflexSubgroup D4 d4Group Φ g ↔ (g = .e ∨ g = .r3s))) ∧
    (∀ x : D4, ¬(∀ g, reflexSubgroup D4 d4Group Φ g ↔
      (d4Group.mul (d4Group.inv x) (d4Group.mul g x) = .e ∨
       d4Group.mul (d4Group.inv x) (d4Group.mul g x) = .s))) ∧
    (∀ g, reflexSubgroup D4 d4Group (reflexType D4 d4Group Φ) g ↔ (g = .e ∨ g = .s)) := by
  have hs : ∀ g, Φ (d4Group.mul g .s) ↔ Φ g := by
    intro g
    have h : ∀ y, Φ y → Φ (d4Group.mul y .s) :=
      fun y hy => hΦ.2.2.1 y .s hy (Or.inr rfl)
    refine ⟨fun hy => ?_, h g⟩
    have hh := h _ hy
    have hss : d4Group.mul (d4Group.mul g .s) .s = g := by cases g <;> rfl
    rwa [hss] at hh
  obtain ⟨a, he, hr2⟩ := encode (hΦ.2.2.2 .e)
  obtain ⟨b, hr, hr3⟩ := encode (hΦ.2.2.2 .r)
  have ht : Φ = fun x => dType a b x = true := by
    funext x
    apply propext
    cases x
    · exact he
    · exact hr
    · exact hr2
    · exact hr3
    · exact (hs .e).trans he
    · exact (hs .r).trans hr
    · exact (hs .r2).trans hr2
    · exact (hs .r3).trans hr3
  have table := dTable a b
  rw [← ht] at table
  obtain ⟨hp, hl⟩ := table
  refine ⟨hp, hl, ?_, fun g => (double d4Group Φ g).trans (hp g)⟩
  intro x hx
  rcases hl with h | h
  · have bad := (hx .rs).mp ((h .rs).mpr (Or.inr rfl))
    cases x <;> rcases bad with h' | h' <;> cases h'
  · have bad := (hx .r3s).mp ((h .r3s).mpr (Or.inr rfl))
    cases x <;> rcases bad with h' | h' <;> cases h'

end OMA.CMHelpers

open OMA.CMHelpers in
theorem OMA.solution : type_of% @OMA.S_mo_513730.main :=
  ⟨generalCase, abelian, cyclic, biquadratic, dihedral⟩
