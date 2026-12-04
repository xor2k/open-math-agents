import OMAStatements.S_mo_100876

open OMA.S_mo_100876

private lemma mo100876_ofFn_get (s : List Bool) :
    List.ofFn (fun i : Fin s.length => s[i.val]) = s := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

private lemma mo100876_init_prefix {s t : List Bool} {A : ℕ → Bool}
    (ht : IsInit t A) (hlen : s.length ≤ t.length) (hs : IsInit s A) :
    s <+: t := by
  apply List.prefix_iff_eq_take.mpr
  apply List.ext_getElem
  · simp [Nat.min_eq_left hlen]
  · intro i hi hj
    rw [List.getElem_take]
    exact (hs i hi).trans (ht i (Nat.lt_of_lt_of_le hi hlen)).symm

theorem OMA.solution : type_of% @OMA.S_mo_100876.main := by
  classical
  intro Phi hPhi Q hQ _ hconv A hInf _ n y hy
  obtain ⟨s, hs, hns⟩ : ∃ s : List Bool, IsInit (Q s) A ∧ n ≤ s.length := by
    by_contra! h
    let encode : (Σ k : Fin n, Fin k.val → Bool) → List Bool :=
      fun x => List.ofFn x.2
    apply hInf
    apply (Set.finite_range encode).subset
    intro s hs
    let k : Fin n := ⟨s.length, h s hs⟩
    exact ⟨⟨k, fun i => s[i.val]⟩, mo100876_ofFn_get s⟩
  let t := s.take n
  have htlen : t.length = n := by simp [t, Nat.min_eq_left hns]
  have hts : t <+: s := List.take_prefix n s
  have htA : IsInit (Q t) A := by
    rw [List.prefix_iff_eq_take.mp (hQ s t hts)]
    intro i hi
    rw [List.getElem_take]
    apply hs
  obtain ⟨r, hr, hyr⟩ := hy
  have htconv := hconv t
  rw [htlen] at htconv
  obtain ⟨z, hz⟩ : ∃ z, Phi (Q t) n = some z := by
    cases he : Phi (Q t) n with
    | none => simp [he] at htconv
    | some z => exact ⟨z, rfl⟩
  have hzy : z = y := by
    rcases le_total (Q t).length r.length with hle | hle
    · have hp := mo100876_init_prefix hr hle htA
      exact Option.some.inj ((hPhi (Q t) r n z hp hz).symm.trans hyr)
    · have hp := mo100876_init_prefix htA hle hr
      exact Option.some.inj (hz.symm.trans (hPhi r (Q t) n y hp hyr))
  let v : Fin n → Bool := fun i => t[i.val]'(by rw [htlen]; exact i.isLt)
  have hv : List.ofFn v = t := by
    apply List.ext_getElem
    · simp [htlen]
    · intro i hi hj
      simp [v]
  have hsup := Finset.le_sup
    (f := fun v : Fin n → Bool => (Phi (Q (List.ofFn v)) n).getD 0)
    (Finset.mem_univ v)
  simpa [hv, hz, hzy] using hsup
