import OMAStatements.S_mo_391235

open OMA.S_mo_391235

private lemma mo391235_conj_mul {G : Type*} [Group G] (a b z : G) :
    (a * b) * z * (a * b)⁻¹ = a * (b * z * b⁻¹) * a⁻¹ := by
  rw [mul_inv_rev]
  simp only [mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_391235.main := by
  intro G W R K _ _ _ _ N p n hp x hx χ ht s hs hn u v b
  let d : p.ker := ⟨(n (u * v))⁻¹ * (n u * n v), by simp [hp]⟩
  change s (u * v) b * (χ b d : K) = s u (v • b) * s v b ∧
    ((χ b d : K) = 1 ∨ (χ b d : K) = -1)
  have hd : (n (u * v) : G) * ((d : N) : G) = (n u : G) * (n v : G) := by
    change (n (u * v) : G) * ((n (u * v) : G)⁻¹ * ((n u : G) * (n v : G))) = _
    simp [← mul_assoc]
  have h := hx ((u * v) • b) (calc
    x ((u * v) • b) (s (u * v) b * ((χ b d : K) * 1)) =
        (n (u * v) : G) * x b ((χ b d : K) * 1) * (n (u * v) : G)⁻¹ :=
      (hn (u * v) b _).symm
    _ = ((n u : G) * (n v : G)) * x b 1 * ((n u : G) * (n v : G))⁻¹ := by
      rw [← ht d b 1, ← mo391235_conj_mul, hd]
    _ = x ((u * v) • b) (s u (v • b) * (s v b * 1)) := by
      rw [mo391235_conj_mul, hn v, hn u, mul_smul])
  simp only [mul_one] at h
  refine ⟨h, ?_⟩
  have hh : s (u * v) b * s (u * v) b = 1 := by
    rcases hs (u * v) b with hs' | hs' <;> simp [hs']
  have hdval : (χ b d : K) = s (u * v) b * (s u (v • b) * s v b) := calc
    _ = (s (u * v) b * s (u * v) b) * (χ b d : K) := by rw [hh, one_mul]
    _ = _ := by rw [mul_assoc, h]
  rw [hdval]
  rcases hs (u * v) b with huv | huv <;>
    rcases hs u (v • b) with hu | hu <;>
    rcases hs v b with hv | hv <;>
    simp [huv, hu, hv]
