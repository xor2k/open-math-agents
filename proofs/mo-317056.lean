import OMAStatements.S_mo_317056

/-!
# The torus contains an embedded circle that does not separate it

Source: https://mathoverflow.net/questions/317056
Credit: @Kay0k1

The question asks whether the Moore and Bing characterization of the 2-sphere (no embedded
0-sphere separates, every embedded circle separates) extends to closed surfaces of genus g.
Main records the obstruction in genus one: the torus Circle x Circle contains a topologically
embedded circle whose complement is connected, so the Jordan separation condition fails and any
genus g characterization must replace it. Scope: only this genus one obstruction is
formalized; no characterization of genus g surfaces is stated or proved, and the reference
request itself is not answered.
-/

open OMA.S_mo_317056

theorem OMA.solution : type_of% @OMA.S_mo_317056.main := by
  have hS : IsConnected ({1}ᶜ : Set Circle) := by
    have h : ({1}ᶜ : Set Circle) = Circle.exp '' Set.Ioo 0 (2 * Real.pi) := by
      ext z
      constructor
      · intro hz
        have hz1 : z ≠ 1 := hz
        have he := Circle.exp_arg z
        have hlo := Complex.neg_pi_lt_arg (z : ℂ)
        have hhi := Complex.arg_le_pi (z : ℂ)
        have hpi := Real.pi_pos
        rcases lt_trichotomy (Complex.arg (z : ℂ)) 0 with hneg | hzero | hpos
        · refine ⟨Complex.arg (z : ℂ) + 2 * Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
          have h2 : Circle.exp (2 * Real.pi) = 1 :=
            Circle.exp_eq_one.mpr ⟨1, by simp⟩
          rw [Circle.exp_add, h2, mul_one, he]
        · exfalso
          apply hz1
          rw [← he, hzero, Circle.exp_zero]
        · exact ⟨Complex.arg (z : ℂ), ⟨hpos, by linarith⟩, he⟩
      · rintro ⟨t, ⟨h0, h1⟩, rfl⟩ hmem
        have h1' : Circle.exp t = 1 := hmem
        obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp h1'
        have hpi := Real.pi_pos
        have hn0 : (0 : ℝ) < n := by
          by_contra hcon
          have hcon := not_lt.mp hcon
          nlinarith
        have hn1 : (n : ℝ) < 1 := by
          by_contra hcon
          have hcon := not_lt.mp hcon
          nlinarith
        have a0 : (0 : ℤ) < n := by exact_mod_cast hn0
        have a1 : n < (1 : ℤ) := by exact_mod_cast hn1
        omega
    rw [h]
    exact (isConnected_Ioo (by positivity)).image _ Circle.exp.continuous.continuousOn
  have hU : IsConnected (Set.univ : Set Circle) := by
    have h := (isConnected_univ (α := ℝ)).image Circle.exp Circle.exp.continuous.continuousOn
    rwa [Set.image_univ, Set.range_eq_univ.mpr (fun z => ⟨_, Circle.exp_arg z⟩)] at h
  refine ⟨fun z => (1, z), ?_, ?_⟩
  · have hc : Continuous (fun z : Circle => ((1 : Circle), z)) := by fun_prop
    have hi : Function.Injective (fun z : Circle => ((1 : Circle), z)) := by
      intro a b hab
      exact (Prod.mk.inj hab).2
    exact (hc.isClosedEmbedding hi).isEmbedding
  · have hr : (Set.range (fun z : Circle => ((1 : Circle), z)))ᶜ
        = ({1}ᶜ : Set Circle) ×ˢ (Set.univ : Set Circle) := by
      ext ⟨a, b⟩
      constructor
      · intro hab
        refine ⟨?_, trivial⟩
        intro ha
        apply hab
        have ha' : a = 1 := ha
        exact ⟨b, by rw [ha']⟩
      · rintro ⟨ha, -⟩ ⟨y, hy⟩
        apply ha
        exact (Prod.mk.inj hy).1.symm
    rw [hr]
    exact hS.prod hU
