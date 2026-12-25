import OMAStatements.S_mo_209311
import Mathlib

open CategoryTheory OMA.S_mo_209311

theorem OMA.solution : type_of% @OMA.S_mo_209311.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C _ mapObj mapPre hcomp _ S
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro X Y s hs Z hZ
      exact hZ s hs
    · intro X Y Z f g hf hg W hW
      have heq : (mapPre (f ≫ g) : mapObj Z W → mapObj X W) =
          mapPre f ∘ mapPre g := funext fun h => hcomp f g h
      change Function.Bijective (mapPre (f ≫ g) : mapObj Z W → mapObj X W)
      rw [heq]
      exact (hf W hW).comp (hg W hW)
    · intro X Y Z f g hf hfg W hW
      have heq : (mapPre (f ≫ g) : mapObj Z W → mapObj X W) =
          mapPre f ∘ mapPre g := funext fun h => hcomp f g h
      have hfg' : Function.Bijective (mapPre (f ≫ g) : mapObj Z W → mapObj X W) := hfg W hW
      rw [heq] at hfg'
      exact (Function.Bijective.of_comp_iff' (hf W hW) _).mp hfg'
    · intro X Y Z f g hg hfg W hW
      have heq : (mapPre (f ≫ g) : mapObj Z W → mapObj X W) =
          mapPre f ∘ mapPre g := funext fun h => hcomp f g h
      have hfg' : Function.Bijective (mapPre (f ≫ g) : mapObj Z W → mapObj X W) := hfg W hW
      rw [heq] at hfg'
      exact (Function.Bijective.of_comp_iff _ (hg W hW)).mp hfg'
    · rintro A B A' B' f g ⟨iA, rA, iB, rB, hA, hB, hfg, hgr⟩ hg W hW
      have h1 : ∀ x : mapObj B W, mapPre iB (mapPre rB x) = x := fun x => by
        rw [← hcomp iB rB x, hB, ‹∀ {X Z : C} (h : mapObj X Z), mapPre (𝟙 X) h = h›]
      have h2 : ∀ x : mapObj A W, mapPre iA (mapPre rA x) = x := fun x => by
        rw [← hcomp iA rA x, hA, ‹∀ {X Z : C} (h : mapObj X Z), mapPre (𝟙 X) h = h›]
      have hsq1 : ∀ x : mapObj B' W, mapPre f (mapPre iB x) = mapPre iA (mapPre g x) := fun x => by
        rw [← hcomp f iB x, hfg, hcomp iA g x]
      have hsq2 : ∀ x : mapObj B W, mapPre g (mapPre rB x) = mapPre rA (mapPre f x) := fun x => by
        rw [← hcomp g rB x, hgr, hcomp rA f x]
      have hgb : Function.Bijective (mapPre g : mapObj B' W → mapObj A' W) := hg W hW
      constructor
      · intro b₁ b₂ hb
        dsimp only at hb
        have h' : mapPre g (mapPre rB b₁) = mapPre g (mapPre rB b₂) := by
          rw [hsq2, hsq2, hb]
        have hr := hgb.1 h'
        calc b₁ = mapPre iB (mapPre rB b₁) := (h1 b₁).symm
          _ = mapPre iB (mapPre rB b₂) := congrArg (mapPre iB) hr
          _ = b₂ := h1 b₂
      · intro a
        rcases hgb.2 (mapPre rA a) with ⟨b', hb'⟩
        refine ⟨mapPre iB b', ?_⟩
        dsimp only
        rw [hsq1, hb', h2]
  · intro C _ mapObj mapPre S₁ S₂ hloc X Y f
    exact ⟨fun hf Z hZ => hf Z ((hloc Z).mpr hZ), fun hf Z hZ => hf Z ((hloc Z).mp hZ)⟩
  · intro C _ mapObj mapPre S₁ S₂ hwe Z hZ X Y s hs
    exact (hwe s).mpr (fun W hW => hW s hs) Z hZ
  · intro C _ M₁ M₂
    constructor
    · rintro ⟨hcof, haccof⟩
      constructor
      · intro X Y p hp
        rw [M₁.fib_iff_rlp]
        intro A B f hwf hcf u v huv
        have h := haccof f ⟨hwf, hcf⟩
        exact (M₂.fib_iff_rlp p).mp hp f h.1 h.2 u v huv
      · intro X Y p ⟨hwp, hfp⟩
        rw [M₁.acfib_iff_rlp]
        intro A B f hcf u v huv
        exact (M₂.acfib_iff_rlp p).mp ⟨hwp, hfp⟩ f (hcof f hcf) u v huv
    · rintro ⟨hfib, hacfib⟩
      constructor
      · intro X Y f hf
        rw [M₂.cof_iff_llp]
        intro A B p hwp hfp u v huv
        have h := hacfib p ⟨hwp, hfp⟩
        exact (M₁.cof_iff_llp f).mp hf p h.1 h.2 u v huv
      · intro X Y f ⟨hwf, hcf⟩
        rw [M₂.accof_iff_llp]
        intro A B p hfp u v huv
        exact (M₁.accof_iff_llp f).mp ⟨hwf, hcf⟩ p (hfib p hfp) u v huv
