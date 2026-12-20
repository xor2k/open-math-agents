import OMAStatements.S_mo_166193

namespace OMA_Helpers
open OMA.S_mo_166193

theorem exists_ne {K : Type} (add : K → K → K) (zero : K) (h0 : add zero zero = zero) :
    ∀ l : List K, expand add zero l ≠ zero → ∃ t ∈ l, t ≠ zero := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons x xs ih =>
    intro h
    by_cases hx : x = zero
    · have : expand add zero xs ≠ zero := by
        intro h'; apply h; simp only [expand]; rw [hx, h', h0]
      obtain ⟨t, ht, htz⟩ := ih this
      exact ⟨t, List.mem_cons_of_mem _ ht, htz⟩
    · exact ⟨x, List.mem_cons_self .., hx⟩

theorem len_le {X : Type} (d : X → Nat) (hd : ∀ x, 1 ≤ d x) :
    ∀ l : List X, l.length ≤ sum d l := by
  intro l
  induction l with
  | nil => simp [sum]
  | cons x xs ih => simp only [sum, List.length_cons]; have := hd x; omega

theorem pos_of_ne {l : List Nat} (h : l ≠ []) : 1 ≤ sum (fun j => j+1) l := by
  cases l with
  | nil => exact absurd rfl h
  | cons x xs => simp only [sum]; omega

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_166193.main := by
  intro I Q K zero add deg bad rank det terms factors h0 hdeg hrank hexp hfac
  have part1 : (∀ i, bad i ≠ []) → ∀ q, rank q ≤ det q := by
    intro hb q
    obtain ⟨t, ht, htz⟩ := OMA_Helpers.exists_ne add zero h0 _ (hexp q)
    obtain ⟨hl, z, hz⟩ := hfac q t ht htz
    have hd : ∀ i, 1 ≤ deg i := by
      intro i; have := OMA_Helpers.pos_of_ne (hb i); have := hdeg i; omega
    have := OMA_Helpers.len_le deg hd (factors q t)
    omega
  refine ⟨part1, fun hq => ⟨fun hpos i hbi => ?_, fun hb q => ?_⟩⟩
  · obtain ⟨q, hq'⟩ := hq i
    have h1 := hdeg i
    rw [hbi] at h1
    simp only [OMA.S_mo_166193.sum] at h1
    have := hpos q
    omega
  · have := part1 hb q
    have := hrank q
    omega
