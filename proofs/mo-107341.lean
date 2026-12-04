import OMAStatements.S_mo_107341

open OMA.S_mo_107341

lemma OMA.mo107341_mem_sublists_toFinset {α : Type*} [DecidableEq α]
    (xs : List α) (s : Finset α) (h : ∀ x ∈ s, x ∈ xs) :
    s ∈ xs.sublists.map List.toFinset := by
  refine List.mem_map.mpr ⟨xs.filter (fun x => decide (x ∈ s)), ?_, ?_⟩
  · exact List.mem_sublists.mpr List.filter_sublist
  · apply Finset.ext
    intro x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => hx.2, fun hx => ⟨h x hx, hx⟩⟩

lemma OMA.mo107341_mem_sorted_univ_sublists {α : Type*} [LinearOrder α] [Fintype α]
    (s : Finset α) :
    s ∈ ((Finset.univ : Finset α).sort (· ≤ ·)).sublists.map List.toFinset := by
  apply OMA.mo107341_mem_sublists_toFinset
  intro x hx
  simp only [Finset.mem_sort, Finset.mem_univ]

theorem OMA.solution : type_of% @OMA.S_mo_107341.main := by
  intro L R A orderL orderR finiteL finiteR addA orderA adj decAdj cL cR
  let ls := ((Finset.univ : Finset L).sort (· ≤ ·)).sublists.map List.toFinset
  let rs := ((Finset.univ : Finset R).sort (· ≤ ·)).sublists.map List.toFinset
  let ks := ls.flatMap fun l => rs.map fun r => (l, r)
  let fs := ks.sublists.map List.toFinset
  let candidates := fs.filter fun F => decide (Covers adj F)
  have hsolve : Solve adj cL cR = List.argmin (Weight cL cR) candidates := rfl
  have hks (K : Biclique L R) : K ∈ ks := by
    rcases K with ⟨l, r⟩
    change (l, r) ∈ ls.flatMap (fun s => rs.map fun t => (s, t))
    refine List.mem_flatMap.mpr ⟨l, OMA.mo107341_mem_sorted_univ_sublists l, ?_⟩
    exact List.mem_map.mpr ⟨r, OMA.mo107341_mem_sorted_univ_sublists r, rfl⟩
  have hmem (F : Finset (Biclique L R)) : F ∈ candidates ↔ Covers adj F := by
    change F ∈ fs.filter (fun G => decide (Covers adj G)) ↔ Covers adj F
    simp only [List.mem_filter, decide_eq_true_eq]
    constructor
    · exact And.right
    · intro hF
      refine ⟨?_, hF⟩
      change F ∈ ks.sublists.map List.toFinset
      exact OMA.mo107341_mem_sublists_toFinset ks F (fun K _ => hks K)
  rw [hsolve]
  constructor
  · rw [List.argmin_eq_none, List.eq_nil_iff_forall_not_mem]
    constructor
    · rintro h ⟨F, hF⟩
      exact h F ((hmem F).mpr hF)
    · intro h F hF
      exact h ⟨F, (hmem F).mp hF⟩
  · intro F hF
    have hm : F ∈ List.argmin (Weight cL cR) candidates := by
      simpa only [hF] using Option.mem_some_self F
    refine ⟨(hmem F).mp (List.argmin_mem hm), ?_⟩
    intro G hG
    exact List.le_of_mem_argmin ((hmem G).mpr hG) hm
