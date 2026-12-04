import OMAStatements.S_mo_304746

open OMA.S_mo_304746

def mo304746Diagonal (K : Type) [Field K] : Subalgebra K (K × K × K) where
  carrier := {a | a.1 = a.2.1}
  mul_mem' {a b} ha hb := by
    change a.1 = a.2.1 at ha
    change b.1 = b.2.1 at hb
    change a.1 * b.1 = a.2.1 * b.2.1
    rw [ha, hb]
  one_mem' := rfl
  add_mem' {a b} ha hb := by
    change a.1 = a.2.1 at ha
    change b.1 = b.2.1 at hb
    change a.1 + b.1 = a.2.1 + b.2.1
    rw [ha, hb]
  zero_mem' := rfl
  algebraMap_mem' k := by
    change k = k
    rfl

def mo304746Second (K : Type) [Field K] :
    (K × K × K) →ₗ[K] (K × K × K) where
  toFun x := (x.2.1, 0, 0)
  map_add' x y := by
    change (x.2.1 + y.2.1, (0 : K), (0 : K)) =
      (x.2.1 + y.2.1, (0 : K) + 0, (0 : K) + 0)
    simp
  map_smul' r x := by
    change (r * x.2.1, (0 : K), (0 : K)) =
      (r * x.2.1, r * 0, r * 0)
    simp

def mo304746Third (K : Type) [Field K] :
    (K × K × K) →ₗ[K] (K × K × K) where
  toFun x := (x.2.2, 0, 0)
  map_add' x y := by
    change (x.2.2 + y.2.2, (0 : K), (0 : K)) =
      (x.2.2 + y.2.2, (0 : K) + 0, (0 : K) + 0)
    simp
  map_smul' r x := by
    change (r * x.2.2, (0 : K), (0 : K)) =
      (r * x.2.2, r * 0, r * 0)
    simp

theorem OMA.solution : type_of% @OMA.S_mo_304746.main := by
  constructor
  · intro K A _ _ _ B E F G
    intros
    refine ⟨?_, ?_, ?_⟩
    · intro f b x
      exact f.map_smul (b : A) x
    · intro b x
      rfl
    · intro f g hf hg b x
      change g (f ((b : A) • x)) = (b : A) • g (f x)
      rw [hf b x, hg b (f x)]
  · intro K _
    refine ⟨mo304746Diagonal K, ⟨mo304746Second K, ?_, ?_⟩,
      ⟨mo304746Third K, ?_⟩⟩
    · intro b x
      have hb : (b : K × K × K).1 = (b : K × K × K).2.1 := b.property
      change ((b : K × K × K).2.1 * x.2.1, (0 : K), (0 : K)) =
        ((b : K × K × K).1 * x.2.1, (b : K × K × K).2.1 * 0,
          (b : K × K × K).2.2 * 0)
      simp [hb]
    · intro h
      have he := congrArg Prod.fst (h (0, 1, 0) (0, 1, 0))
      change (1 : K) * 1 = 0 * 1 at he
      simpa using he
    · intro h
      let b : mo304746Diagonal K := ⟨(0, 0, 1), rfl⟩
      have he := congrArg Prod.fst (h b (0, 0, 1))
      change (1 : K) * 1 = 0 * 1 at he
      simpa using he
