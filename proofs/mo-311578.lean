import OMAStatements.S_mo_311578
import Mathlib.Tactic

namespace OMA.S_mo_311578.Proof

private theorem neg_unique (G : AbGroup) (a b : G.carrier)
    (h : G.add a b = G.zero) : b = G.neg a := by
  have hc := congrArg (G.add (G.neg a)) h
  rwa [← G.add_assoc, G.add_comm (G.neg a) a, G.add_neg, G.zero_add, G.add_zero] at hc

private theorem neg_add (G : AbGroup) (a b : G.carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  symm
  apply neg_unique
  rw [G.add_assoc, G.add_comm b (G.add (G.neg a) (G.neg b)),
    G.add_assoc, G.add_comm (G.neg b) b, G.add_neg, G.add_zero, G.add_neg]

private theorem pair_symm (G : AbGroup) (chi : G.carrier → Int) (x y : G.carrier) :
    beauvillePair G chi x y = beauvillePair G chi y x := by
  unfold beauvillePair
  rw [G.add_comm x y]
  omega

private theorem pair_biadditive (G : AbGroup) (chi : G.carrier → Int)
    (hq : IsQuadraticOn G chi) : IsBiadditive G (beauvillePair G chi) := by
  have hl : ∀ a b c, beauvillePair G chi (G.add a b) c =
      beauvillePair G chi a c + beauvillePair G chi b c := by
    intro a b c
    have h := hq (G.neg a) (G.neg b) (G.neg c)
    simp only [beauvillePair, neg_add]
    omega
  refine ⟨hl, ?_⟩
  intro x y z
  rw [pair_symm G chi x (G.add y z), hl, pair_symm G chi y x, pair_symm G chi z x]

private theorem agree (G : AbGroup) (V : G.carrier → Prop)
    (hgen : ∀ x, ∃ a b, V a ∧ V b ∧ x = G.add a (G.neg b))
    (f g : G.carrier → Int)
    (hf : ∀ a b, f (G.add a b) = f a + f b)
    (hg : ∀ a b, g (G.add a b) = g a + g b)
    (he : ∀ a, V a → f a = g a) (x : G.carrier) : f x = g x := by
  obtain ⟨a, b, ha, hb, hx⟩ := hgen x
  have hxb : G.add x b = a := by
    rw [hx, G.add_assoc, G.add_comm (G.neg b) b, G.add_neg, G.add_zero]
  have h₁ := hf x b
  have h₂ := hg x b
  rw [hxb, he a ha, he b hb] at h₁
  rw [hxb] at h₂
  omega

private theorem twice_chi (d : Int) : 2 * chiP2 d = (d + 1) * (d + 2) := by
  have h : d % 2 = 0 ∨ d % 2 = 1 := by omega
  have hp : ∃ k : Int, (d + 1) * (d + 2) = 2 * k := by
    rcases h with h | h
    · have he : d + 2 = 2 * (d / 2 + 1) := by omega
      refine ⟨(d + 1) * (d / 2 + 1), ?_⟩
      rw [he]
      ring
    · have he : d + 1 = 2 * (d / 2 + 1) := by omega
      refine ⟨(d / 2 + 1) * (d + 2), ?_⟩
      rw [he]
      ring
  obtain ⟨k, hk⟩ := hp
  unfold chiP2
  rw [hk, Int.mul_ediv_cancel_left _ (by decide)]

end OMA.S_mo_311578.Proof

open OMA.S_mo_311578 OMA.S_mo_311578.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_311578.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G chi
    refine ⟨pair_symm G chi, ?_, pair_biadditive G chi⟩
    intro x y chiD chiDD' chiInter hD hDD' hInter
    unfold beauvillePair
    omega
  · intro G I_alg I_top V halg htop hgen he x y
    apply agree G V hgen (fun a => I_alg a y) (fun a => I_top a y)
      (fun a b => halg.1 a b y) (fun a b => htop.1 a b y) _ x
    intro a ha
    exact agree G V hgen (I_alg a) (I_top a) (halg.2 a) (htop.2 a)
      (fun b hb => he a b ha hb) y
  · intro a1 b1 a2 b2 c1 d1 c2 d2
    have hd :
        complexBasisDet4 a1 b1 a2 b2 c1 d1 c2 d2 =
          detCRe a1 b1 a2 b2 c1 d1 c2 d2 * detCRe a1 b1 a2 b2 c1 d1 c2 d2 +
          detCIm a1 b1 a2 b2 c1 d1 c2 d2 * detCIm a1 b1 a2 b2 c1 d1 c2 d2 := by
      unfold complexBasisDet4 det3 detCRe detCIm
      ring
    refine ⟨hd, ?_⟩
    rw [hd]
    intro hn
    rcases hn with hr | hi
    · exact add_pos_of_pos_of_nonneg (by simpa only [pow_two] using sq_pos_of_ne_zero hr)
        (mul_self_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _)
        (by simpa only [pow_two] using sq_pos_of_ne_zero hi)
  · constructor
    · intro a b
      change chiP2 0 - chiP2 (-a) - chiP2 (-b) + chiP2 (-(a + b)) = a * b
      have h : 2 * (chiP2 0 - chiP2 (-a) - chiP2 (-b) + chiP2 (-(a + b))) =
          2 * (a * b) := by
        linear_combination twice_chi 0 - twice_chi (-a) - twice_chi (-b) +
          twice_chi (-(a + b))
      omega
    · intro p q
      unfold beauvillePair picP1P1 chiP1P1
      dsimp
      ring
