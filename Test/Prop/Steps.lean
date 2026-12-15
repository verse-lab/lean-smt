import Smt

/-! With `stepTheorems`, each step of a reconstructed proof is a theorem of its own. Without it, the
proof refers to no theorem of this file, so it can move to another environment. -/

theorem chain (p q r : Prop) (hp : p) (hpq : ¬p ∨ q) (hqr : ¬q ∨ r) : r := by
  smt +stepTheorems [*]

theorem quantified {α : Type} [Nonempty α] (f : α → α) (p : α → Prop) (a : α) (ha : p a)
    (h : ∀ x, p x → p (f x)) : p (f (f a)) := by
  smt +stepTheorems [*]

theorem selfContained (p q r : Prop) (hp : p) (hpq : ¬p ∨ q) (hqr : ¬q ∨ r) : r := by
  smt [*]

#print axioms chain
#print axioms quantified
#print axioms selfContained

open Lean in
/-- Whether the proof of `thm` uses a constant of this file. -/
def usesLocal (thm : Name) : CoreM Bool := do
  let env ← getEnv
  let some info := env.checked.get.find? thm | throwError "no {thm}"
  return info.getUsedConstantsAsSet.toList.any fun n => (env.getModuleIdxFor? n).isNone

#eval usesLocal ``chain
#eval usesLocal ``quantified
#eval usesLocal ``selfContained
