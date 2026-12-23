import OMAStatements.S_mo_105798
import Mathlib

namespace OMA_Helpers

lemma inj_iff {R X Y : Type} [AddCommGroup R] [AddCommGroup X] [AddCommGroup Y]
    (i : R →+ X) (r : X →+ Y) (hi : Function.Injective i)
    (eX : ∀ x, r x = 0 ↔ ∃ z, i z = x) : Subsingleton R ↔ Function.Injective r := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h x hx
    obtain ⟨z, rfl⟩ := (eX x).1 hx
    rw [Subsingleton.elim z 0, map_zero]
  · intro h
    refine ⟨fun a b => hi ?_⟩
    rw [h _ ((eX _).2 ⟨a, rfl⟩), h _ ((eX _).2 ⟨b, rfl⟩)]

lemma step {A B R X Y : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup R]
    [AddCommGroup X] [AddCommGroup Y]
    (s : A →+ B) (d : B →+ R) (i : R →+ X) (r : X →+ Y)
    (eB : ∀ y, d y = 0 ↔ ∃ x, s x = y) (eR : ∀ z, i z = 0 ↔ ∃ y, d y = z)
    (eX : ∀ x, r x = 0 ↔ ∃ z, i z = x) :
    Subsingleton R ↔ Function.Surjective s ∧ Function.Injective r := by
  constructor
  · intro h
    exact ⟨fun y => (eB y).1 (Subsingleton.elim _ _),
      (inj_iff i r (fun a b _ => Subsingleton.elim a b) eX).1 h⟩
  · rintro ⟨hs, hr⟩
    refine (inj_iff i r ((injective_iff_map_eq_zero i).2 fun z hz => ?_) eX).2 hr
    obtain ⟨y, rfl⟩ := (eR z).1 hz
    exact (eB y).2 (hs y)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_105798.main := by
  intro n k hk hn P b
  letI := P.xg
  letI := P.yg
  letI := P.rg
  have h0 : Subsingleton (P.R 0) ↔ Function.Injective (P.r 0) :=
    OMA_Helpers.inj_iff (P.i 0) (P.r 0) P.start (P.exX 0)
  have hs : ∀ q, Subsingleton (P.R (q+1)) ↔
      Function.Surjective (P.r q) ∧ Function.Injective (P.r (q+1)) := fun q =>
    OMA_Helpers.step (P.r q) (P.d q) (P.i (q+1)) (P.r (q+1)) (P.exY q) (P.exR q) (P.exX (q+1))
  have hd : ∀ q j, q + j = n → (Subsingleton (P.H j) ↔ Subsingleton (P.R q)) := by
    intro q j h
    obtain rfl : j = n - q := by omega
    exact (P.dual q (by omega)).subsingleton_congr.symm
  have hb : b + 2 * k = n + 1 := by omega
  have hrange : ∀ m, (∀ q, q ≤ m → Subsingleton (P.R q)) ↔
      (∀ q, q < m → Function.Bijective (P.r q)) ∧ Function.Injective (P.r m) := by
    intro m
    induction m with
    | zero => simpa using h0
    | succ m ih =>
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := ih.1 fun q hq => h q (by omega)
        obtain ⟨h3, h4⟩ := (hs m).1 (h _ le_rfl)
        refine ⟨fun q hq => ?_, h4⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
        · exact h1 q hq
        · exact ⟨h2, h3⟩
      · rintro ⟨h1, h2⟩ q hq
        rcases Nat.lt_or_eq_of_le hq with hq | rfl
        · exact ih.2 ⟨fun q hq => h1 q (by omega), (h1 m (by omega)).1⟩ q (by omega)
        · exact (hs m).2 ⟨(h1 m (by omega)).2, h2⟩
  refine ⟨Iff.trans ⟨fun h q hq => ?_, fun h j h1 h2 => ?_⟩ (hrange b), ?_⟩
  · exact (hd q (n - q) (by omega)).1 (h _ (by omega) (by omega))
  · exact (hd (n - j) j (by omega)).2 (h _ (by omega))
  · exact (hd (b+1) (2*k-2) (by omega)).trans (hs b)
