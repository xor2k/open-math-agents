import OMAStatements.S_mo_266266

open OMA.S_mo_266266 Quiver

namespace LoopWord

variable {α : Type}

abbrev Loop (α : Type) := Path (OneObj.pt : OneObj α) OneObj.pt

def word {v : OneObj α} : Path OneObj.pt v → FreeMonoid α
  | .nil => 1
  | .cons p a => word p * FreeMonoid.of (α := α) a

lemma loopInduction (P : Loop α → Prop) (base : P .nil)
    (step : ∀ (p : Loop α) (a : α), P p → P (p.cons a)) (p : Loop α) : P p := by
  suffices h : ∀ (v : OneObj α) (q : Path OneObj.pt v) (e : v = OneObj.pt),
      P (Eq.mp (congrArg (fun w : OneObj α => Path OneObj.pt w) e) q) from h _ p rfl
  intro v q
  induction q with
  | nil => intro e; exact base
  | @cons u v q a ih =>
    cases u
    cases v
    intro e
    exact step q a (ih rfl)

lemma word_mul (p q : Loop α) : word (p * q) = word p * word q := by
  induction q using loopInduction with
  | base => exact (mul_one (word p)).symm
  | step q a ih =>
    change word (p * q) * FreeMonoid.of a = word p * (word q * FreeMonoid.of a)
    rw [ih, mul_assoc]

def readWord (α : Type) : FreeMonoid α →* Loop α :=
  FreeMonoid.lift fun a : α => Path.nil.cons a

lemma read_of (a : α) : readWord α (FreeMonoid.of a) = Path.nil.cons a := by
  simp [readWord]

end LoopWord

open LoopWord

theorem OMA.solution : type_of% @OMA.S_mo_266266.main := by
  intro α
  refine ⟨{ toFun := word
            invFun := readWord α
            left_inv := ?_
            right_inv := ?_
            map_mul' := word_mul }, ?_⟩
  · intro p
    induction p using loopInduction with
    | base => exact map_one (readWord α)
    | step p a ih =>
      change readWord α (word p * FreeMonoid.of a) = p.cons a
      rw [map_mul, read_of, ih]
      rfl
  · intro x
    induction x using FreeMonoid.recOn with
    | one => rw [map_one]; rfl
    | of_mul a x ih =>
      rw [map_mul, word_mul, ih, read_of]
      change 1 * FreeMonoid.of a * x = _
      rw [one_mul]
  · intro a
    exact one_mul (FreeMonoid.of a)
