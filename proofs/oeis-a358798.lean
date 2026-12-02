import OMAStatements.S_oeis_a358798
import Mathlib

namespace OMA.A358798Aux
open OMA.S_oeis_a358798

lemma cov_mono {a : ℕ → ℕ} {n m e : ℕ} (h : n ≤ m) (hc : Covered a n e) : Covered a m e := by
  obtain ⟨i, j, h1, h2, h3, h4, h5⟩ := hc
  exact ⟨i, j, h1, by omega, h3, by omega, h5⟩

lemma terms_prime {a : ℕ → ℕ} (hr : Runs a) : ∀ k, 1 ≤ k → (a k).Prime := by
  obtain ⟨h1, h2, hs⟩ := hr
  intro k hk
  rcases k with _ | _ | _ | n
  · omega
  · rw [h1]; exact Nat.prime_two
  · rw [h2]; exact Nat.prime_three
  · obtain ⟨e, -, hl⟩ := hs n
    exact hl.1.1

lemma step_cov {a : ℕ → ℕ} (hr : Runs a) (n e : ℕ) (he : IsLeast (missing a (n + 2)) e)
    (hp : IsLeast {p | CanAppend a (n + 2) e p} (a (n + 3))) : Covered a (n + 3) e := by
  rcases hp.1.2 with h | ⟨i, h1, h2, h3⟩
  · exact ⟨n + 3, n + 3, by omega, le_rfl, by omega, le_rfl, h⟩
  · exact ⟨i, n + 3, h1, by omega, by omega, le_rfl, h3⟩

lemma least_ge {a : ℕ → ℕ} (hr : Runs a) : ∀ n e, IsLeast (missing a (n + 2)) e → n + 4 ≤ e := by
  intro n
  induction n with
  | zero => intro e he; have := he.1.1; omega
  | succ n ih =>
    intro e he
    obtain ⟨e0, he0, hp0⟩ := hr.2.2 n
    have h0 := ih e0 he0
    have hc := step_cov hr n e0 he0 hp0
    have hm : e ∈ missing a (n + 2) := by
      obtain ⟨h4, hev, hnc⟩ := he.1
      exact ⟨h4, hev, fun c => hnc (cov_mono (by omega) c)⟩
    have hle := he0.2 hm
    have hne : e ≠ e0 := by
      rintro rfl
      exact he.1.2.2 (by simpa using hc)
    omega

end OMA.A358798Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a358798.main := by
  rintro ⟨a, hr⟩ e h4 hev
  by_cases hc : OMA.S_oeis_a358798.Covered a (e + 2) e
  · obtain ⟨i, j, h1, -, h3, -, h5⟩ := hc
    exact ⟨a i, a j, OMA.A358798Aux.terms_prime hr i h1, OMA.A358798Aux.terms_prime hr j h3, h5⟩
  · exfalso
    obtain ⟨e0, he0, -⟩ := hr.2.2 e
    have := he0.2 (show e ∈ OMA.S_oeis_a358798.missing a (e + 2) from ⟨h4, hev, hc⟩)
    have := OMA.A358798Aux.least_ge hr e e0 he0
    omega
