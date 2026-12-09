import OMAStatements.S_mo_136813
import Mathlib

open OMA.S_mo_136813 hiding Ultrafilter
open OMA.S_mo_136813 renaming Ultrafilter → UF

namespace OMA_Helpers

def disc (α : Type) : TopSpace where
  X := α
  IsClosed _ := True
  closed_empty := trivial
  closed_univ := trivial
  closed_union _ _ := trivial
  closed_inter _ _ := trivial
  closed_sInter _ _ := trivial

theorem contExt {A B : TopSpace} (f g : ContMap A B) (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

theorem maxExt {I : Type} {X : I → TopSpace} {U : UF I} {p q : MaxFilter X U}
    (h : p.mem = q.mem) : p = q := by
  cases p; cases q; cases h; rfl

theorem const_cont (Y : TopSpace) (hY : IsT1 Y) (f : ContMap indiscreteBool Y) (b : Bool) :
    f.toFun b = f.toFun true := by
  rcases f.cont (fun y => y = f.toFun true) (hY _) with h | h
  · exact h b
  · exact absurd rfl (h true)

def contEquiv (Y : TopSpace) (hY : IsT1 Y) :
    ContMap indiscreteBool Y ≃ ContMap unitSpace Y where
  toFun f := ⟨fun _ => f.toFun true, fun _ _ => trivial⟩
  invFun g := ⟨fun _ => g.toFun (), fun F _ => by
    by_cases h : F (g.toFun ())
    · exact Or.inl fun _ => h
    · exact Or.inr fun _ => h⟩
  left_inv f := contExt _ _ (funext fun b => (const_cont Y hY f b).symm)
  right_inv g := contExt _ _ (funext fun u => rfl)

theorem kolm_disc (α : Type) (a b : α) (h : kolmRel (disc α) a b) : a = b :=
  ((h (fun y => y = a) trivial).1 rfl).symm

def kolmEquiv (α : Type) : KolmQuot (disc α) ≃ α where
  toFun q := Quot.lift (r := kolmRel (disc α)) id (fun a b h => kolm_disc α a b h) q
  invFun a := Quot.mk _ a
  left_inv q := by
    refine Quot.inductionOn (r := kolmRel (disc α)) q ?_
    intro a
    rfl
  right_inv a := rfl

def ptFilter {I : Type} {X : I → TopSpace} (U : UF I) (hX : ∀ i, IsT1 (X i))
    (x : ∀ i, (X i).X) : MaxFilter X U where
  mem F := U.sets (fun i => (F i).1 (x i))
  respects {F G} h hm := by
    have h' : U.sets (fun i => ∀ a, (F i).1 a ↔ (G i).1 a) := h
    exact U.upward (U.inter_mem h' hm) (fun i hi => (hi.1 (x i)).1 hi.2)
  top_mem := U.univ_mem
  bot_not_mem := U.empty_not_mem
  upward {F G} hm h := by
    have h' : U.sets (fun i => ∀ a, (F i).1 a → (G i).1 a) := h
    exact U.upward (U.inter_mem h' hm) (fun i hi => hi.1 _ hi.2)
  meet_mem hF hG := U.inter_mem hF hG
  maximal F hF := by
    refine ⟨fun i => ⟨fun a => a = x i, hX i (x i)⟩, ?_, ?_⟩
    · exact U.upward U.univ_mem (fun i _ => rfl)
    · show U.sets (fun i => ∀ a, ((F i).1 a ∧ a = x i) ↔ False)
      rcases U.ultra (fun i => (F i).1 (x i)) with h | h
      · exact absurd h hF
      · refine U.upward h ?_
        intro i hi a
        exact ⟨fun h2 => hi (h2.2 ▸ h2.1), fun h => h.elim⟩

def ptQ {I : Type} {X : I → TopSpace} (U : UF I) (hX : ∀ i, IsT1 (X i)) :
    Quot (@prodEq I X U) → MaxFilter X U :=
  Quot.lift (ptFilter U hX) (fun x y h => by
    apply maxExt
    funext F
    apply propext
    constructor
    · intro hm
      have hm' : U.sets (fun i => (F i).1 (x i)) := hm
      exact U.upward (U.inter_mem h hm') (fun i hi => by rw [← hi.1]; exact hi.2)
    · intro hm
      have hm' : U.sets (fun i => (F i).1 (y i)) := hm
      exact U.upward (U.inter_mem h hm') (fun i hi => by rw [hi.1]; exact hi.2))

theorem ptQ_inj {I : Type} {X : I → TopSpace} (U : UF I) (hX : ∀ i, IsT1 (X i)) :
    ∀ a b, ptQ U hX a = ptQ U hX b → a = b := by
  intro a b
  refine Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => ?_))
  intro h
  have h' : ptFilter U hX x = ptFilter U hX y := h
  apply Quot.sound
  show U.sets (fun i => x i = y i)
  rcases U.ultra (fun i => x i = y i) with h1 | h1
  · exact h1
  · exfalso
    have hx : (ptFilter U hX x).mem (fun i => ⟨fun a => a = x i, hX i (x i)⟩) :=
      U.upward U.univ_mem (fun i _ => rfl)
    have hy : U.sets (fun i => y i = x i) := by
      rw [h'] at hx; exact hx
    exact U.empty_not_mem (U.upward (U.inter_mem hy h1) (fun i hi => hi.2 hi.1.symm))

theorem lt_not_mem (q : UF Nat) (hq : ∀ n, ¬ q.sets (fun k => k = n)) :
    ∀ n, ¬ q.sets (fun k => k < n) := by
  intro n
  induction n with
  | zero =>
    intro h
    exact q.empty_not_mem (q.upward h (fun k hk => absurd hk (Nat.not_lt_zero k)))
  | succ n ih =>
    intro h
    rcases q.ultra (fun k => k < n) with h1 | h1
    · exact ih h1
    · refine hq n (q.upward (q.inter_mem h h1) (fun k hk => ?_))
      obtain ⟨a, b⟩ := hk
      have a' : k < n + 1 := a
      have b' : ¬ k < n := b
      show k = n
      omega

def pFilter (q : UF Nat) : MaxFilter (fun _ : Nat => discreteNat) (principalUF 0) where
  mem F := q.sets (fun k => (F 0).1 k)
  respects {F G} h hm := q.upward hm (fun k hk => (h k).1 hk)
  top_mem := q.univ_mem
  bot_not_mem := q.empty_not_mem
  upward {F G} hm h := q.upward hm (fun k hk => h k hk)
  meet_mem hF hG := q.inter_mem hF hG
  maximal F hF :=
    ⟨fun _ => ⟨fun k => ¬ (F 0).1 k, trivial⟩, (q.ultra _).resolve_left hF,
      fun k => ⟨fun h => h.2 h.1, fun h => h.elim⟩⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_136813.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro I X U
    exact ⟨disc (MaxFilter X U), Equiv.refl _, fun _ => trivial, fun _ => trivial⟩
  · intro Y hY
    exact ⟨contEquiv Y hY⟩
  · rintro ⟨f, g, h⟩
    have h1 := h true
    have h2 := h false
    have e : f.toFun true = f.toFun false := rfl
    rw [e, h2] at h1
    exact absurd h1 (by simp)
  · intro I U p q
    have key : ∀ (r : MaxFilter (fun _ : I => indiscreteBool) U) (F : ClosedFam (fun _ : I => indiscreteBool)),
        r.mem F ↔ U.sets (fun i => ∀ b, (F i).1 b) := by
      intro r F
      constructor
      · intro hm
        rcases U.ultra (fun i => ∀ b, (F i).1 b) with h | h
        · exact h
        · exfalso
          apply r.bot_not_mem
          apply r.respects _ hm
          show U.sets (fun i => ∀ x, (F i).1 x ↔ False)
          refine U.upward h ?_
          intro i hi x
          rcases (F i).2 with h1 | h1
          · exact (hi h1).elim
          · exact ⟨fun hx => (h1 x hx).elim, fun h => h.elim⟩
      · intro h
        refine r.respects (F := famTop) (G := F) ?_ r.top_mem
        exact U.upward h (fun i hi x => ⟨fun _ => hi x, fun _ => trivial⟩)
    apply maxExt
    funext F
    exact propext ((key p F).trans (key q F).symm)
  · intro I X U hX
    refine ⟨disc (Quot (@prodEq I X U)), disc (MaxFilter X U), Equiv.refl _, Equiv.refl _,
      ⟨ptQ U hX, fun _ _ => trivial⟩, ?_, ?_, ?_, ?_⟩
    · exact fun _ => trivial
    · exact ⟨kolmEquiv _⟩
    · exact ptQ_inj U hX
    · intro f
      exact ⟨Quot.lift f.toFun (fun a b h => congrArg f.toFun (kolm_disc _ a b h)), fun x => rfl⟩
  · intro q hq
    refine ⟨pFilter q, ?_, ?_⟩
    · intro n
      have h1 := (q.ultra (fun k => k < n)).resolve_left (lt_not_mem q hq n)
      exact q.upward h1 (fun k hk => by
        have hk' : ¬ k < n := hk
        show n ≤ k
        omega)
    · intro x
      exact ⟨fun _ => ⟨fun k => k ≠ x 0, trivial⟩, (q.ultra _).resolve_left (hq (x 0)),
        fun h => h rfl⟩
