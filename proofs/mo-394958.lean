import OMAStatements.S_mo_394958
open OMA.S_mo_394958

namespace OMA.S_mo_394958

lemma fac_mul_of_central {G X : Type*} [Group G] [Group X]
    (c w : G → X) (hc : ∀ i x, c i * x = x * c i) (g h : G) :
    fac (fun i => c i * w i) g h = fac c g h * fac w g h := by
  have h₁ : (c g * w g) * (c h * w h) = (c g * c h) * (w g * w h) := by
    calc
      _ = c g * ((w g * c h) * w h) := by simp only [mul_assoc]
      _ = _ := by rw [← hc h (w g)]; simp only [mul_assoc]
  have h₂ : Commute (c (g * h)) (w g * w h * (w (g * h))⁻¹) :=
    hc (g * h) _
  unfold fac
  calc
    _ = (c g * c h) * ((w g * w h * (w (g * h))⁻¹) * (c (g * h))⁻¹) := by
      rw [h₁]
      group
    _ = _ := by
      rw [← h₂.inv_left.eq]
      simp only [mul_assoc]

end OMA.S_mo_394958

theorem OMA.solution : type_of% @OMA.S_mo_394958.main := by
  intro G E X _ _ _ q s hq hab a ha p hsurj hp u v t hu hv ht
  let b : G → p.ker := fun i =>
    ⟨t i * (v i * u i)⁻¹, by
      change p (t i * (v i * u i)⁻¹) = 1
      simp only [map_mul, map_inv, ht, hv, hu]
      group⟩
  have ht' : t = fun i => (b i : X) * (v i * u i) := by
    funext i
    change t i = (t i * (v i * u i)⁻¹) * (v i * u i)
    group
  refine ⟨b, ?_⟩
  intro g h
  have hFu : p (fac u g h) = 1 := by
    simp only [fac, map_mul, map_inv, hu]
    group
  have hC : Commute (fac u g h) (v (g * h)) := hp ⟨fac u g h, hFu⟩ _
  have hF :
      fac (fun i => v i * u i) g h =
        (v g * (u g * v h * (u g)⁻¹) * (v (g * h))⁻¹) * fac u g h := by
    calc
      _ = v g * (u g * v h * (u g)⁻¹) * fac u g h * (v (g * h))⁻¹ := by
        unfold fac
        group
      _ = _ := by rw [mul_assoc, hC.inv_right.eq, ← mul_assoc]
  rw [ht', fac_mul_of_central (fun i => (b i : X)) (fun i => v i * u i)
    (fun i x => hp (b i) x) g h, hF]
  group
