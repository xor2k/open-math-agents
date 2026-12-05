import OMAStatements.S_mo_380203

open OMA.S_mo_380203

namespace Mo380203Proof

variable {I K V : Type*} [DecidableEq I] [Field K] [AddCommGroup V] [Module K V]

def wordMap (g : I → V →ₗ[K] V) : List I → V →ₗ[K] V
  | [] => LinearMap.id
  | j :: t => (g j).comp (wordMap g t)

lemma wordMap_apply (g : I → V →ₗ[K] V) (p : List I) (x : V) :
    wordMap g p x = word g x p := by
  induction p with
  | nil => rfl
  | cons j t ih => simp [wordMap, word, ih]

lemma word_append (g : I → V →ₗ[K] V) (p q : List I) (x : V) :
    word g x (p ++ q) = word g (word g x q) p := by
  induction p with
  | nil => rfl
  | cons j t ih => simp [word, ih]

lemma weight_word (A : I → I → K) (lam : I → K)
    (f h : I → V →ₗ[K] V) (v : V)
    (hv : ∀ i, h i v = lam i • v)
    (hh : ∀ i j x, h i (f j x) = f j (h i x) - A i j • f j x)
    (i : I) (q : List I) :
    h i (word f v q) = wt A lam i q • word f v q := by
  induction q with
  | nil => exact hv i
  | cons j t ih =>
    simp only [word, wt, hh, ih, map_smul, sub_smul]

lemma contract_word (A : I → I → K) (lam : I → K)
    (e f h : I → V →ₗ[K] V) (v : V)
    (hv : ∀ i, e i v = 0)
    (he : ∀ i j x, e i (f j x) = f j (e i x) + (if i = j then h i x else 0))
    (i : I) (hw : ∀ q, h i (word f v q) = wt A lam i q • word f v q)
    (q : List I) (T : V →ₗ[K] V) (k : List I → K)
    (hk : ∀ s : List I, s.length + 1 = q.length → T (word f v s) = k s • v) :
    T (e i (word f v q)) = contract A lam i k q • v := by
  induction q generalizing T k with
  | nil => simp [word, hv, contract]
  | cons j t ih =>
    rw [word, he, map_add, contract, add_smul]
    congr 1
    · exact ih (T.comp (f j)) (fun s => k (j :: s)) (by
        intro s hs
        exact hk (j :: s) (by simp only [List.length_cons]; omega))
    · by_cases hij : i = j
      · simp only [if_pos hij, hw, map_smul, hk t (by simp), mul_smul]
      · simp [hij]

lemma word_coeff (A : I → I → K) (lam : I → K)
    (e f h : I → V →ₗ[K] V) (v : V)
    (hv : ∀ i, e i v = 0) (hhv : ∀ i, h i v = lam i • v)
    (he : ∀ i j x, e i (f j x) = f j (e i x) + (if i = j then h i x else 0))
    (hh : ∀ i j x, h i (f j x) = f j (h i x) - A i j • f j x)
    (r q : List I) (hq : r.length = q.length) :
    word e (word f v q) r.reverse = coeff A lam r q • v := by
  induction r generalizing q with
  | nil =>
    cases q with
    | nil => simp [word, coeff]
    | cons j t => simp at hq
  | cons i r ih =>
    rw [List.reverse_cons, word_append]
    change word e (e i (word f v q)) r.reverse = contract A lam i (coeff A lam r) q • v
    rw [← wordMap_apply]
    apply contract_word A lam e f h v hv he i (weight_word A lam f h v hhv hh i)
    intro s hs
    rw [wordMap_apply]
    apply ih
    simp only [List.length_cons] at hq
    omega

end Mo380203Proof

theorem OMA.solution : type_of% @OMA.S_mo_380203.main := by
  intro I K V _ _ _ _ A lam e f h v hv hhv he hh p q hpq
  have hp : p.length = q.length := (List.perm_iff_count.mpr hpq).length_eq
  simpa only [List.reverse_reverse] using
    Mo380203Proof.word_coeff A lam e f h v hv hhv he hh p.reverse q (by simpa using hp)
