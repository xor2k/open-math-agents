import OMAStatements.S_mo_335567

open OMA.S_mo_335567

theorem OMA.solution : type_of% @OMA.S_mo_335567.main := by
  intro G _ N₁ M₁ N M K hM nested iwasawa X₁ X _ _ restrict χ₁ χ
    restriction unipotent H₁ H height₁ height x
  obtain ⟨n, hn, m, hm, k, hk, rfl⟩ := iwasawa x
  obtain ⟨a, ha, u, hu₁, hu, hnu⟩ := nested n hn
  have hmM : m ∈ M := hM hm
  have hum : u * m ∈ M := M.mul_mem hu hmM
  ext c
  change H₁ (n * m * k) (restrict c) = H (n * m * k) c
  have hχ : χ c ⟨u * m, hum⟩ = χ c ⟨m, hmM⟩ := by
    change χ c ((⟨u, hu⟩ : M) * ⟨m, hmM⟩) = χ c ⟨m, hmM⟩
    rw [map_mul, unipotent c u hu hu₁, one_mul]
  calc
    H₁ (n * m * k) (restrict c) =
        Multiplicative.toAdd (χ₁ (restrict c) ⟨m, hm⟩) :=
      height₁ n hn m hm k hk (restrict c)
    _ = Multiplicative.toAdd (χ c ⟨m, hmM⟩) := by
      rw [restriction c m hm]
    _ = Multiplicative.toAdd (χ c ⟨u * m, hum⟩) := by rw [hχ]
    _ = H (a * (u * m) * k) c := (height a ha (u * m) hum k hk c).symm
    _ = H (n * m * k) c := by rw [hnu, mul_assoc a u m]
