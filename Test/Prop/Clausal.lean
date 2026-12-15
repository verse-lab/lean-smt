import Smt

/-! Clausal proof steps: resolution, factoring and reordering. cvc5 gives them as one rule,
`CHAIN_M_RESOLUTION`, or as separate ones when `proof-chain-m-res` is false. -/

open Lean in
/-- Whether `thm` uses `c`, through the theorems of this file. -/
partial def usesConst (thm c : Name) : CoreM Bool := do
  let env ← getEnv
  let rec go (n : Name) : StateM NameSet Bool := do
    if n == c then return true
    if (← get).contains n || (env.getModuleIdxFor? n).isSome then return false
    modify (·.insert n)
    let some info := env.checked.get.find? n | return false
    info.getUsedConstantsAsSet.toList.anyM go
  return (go thm).run' {} |>.run

-- Three pigeons do not fit in two holes.
theorem pigeons (a₁ a₂ b₁ b₂ c₁ c₂ : Prop) (ha : a₁ ∨ a₂) (hb : b₁ ∨ b₂) (hc : c₁ ∨ c₂)
    (hab₁ : ¬a₁ ∨ ¬b₁) (hac₁ : ¬a₁ ∨ ¬c₁) (hbc₁ : ¬b₁ ∨ ¬c₁)
    (hab₂ : ¬a₂ ∨ ¬b₂) (hac₂ : ¬a₂ ∨ ¬c₂) (hbc₂ : ¬b₂ ∨ ¬c₂) : False := by
  smt [*]

theorem pigeonsSeparate (a₁ a₂ b₁ b₂ c₁ c₂ : Prop) (ha : a₁ ∨ a₂) (hb : b₁ ∨ b₂) (hc : c₁ ∨ c₂)
    (hab₁ : ¬a₁ ∨ ¬b₁) (hac₁ : ¬a₁ ∨ ¬c₁) (hbc₁ : ¬b₁ ∨ ¬c₁)
    (hab₂ : ¬a₂ ∨ ¬b₂) (hac₂ : ¬a₂ ∨ ¬c₂) (hbc₂ : ¬b₂ ∨ ¬c₂) : False := by
  smt (extraSolverOptions := [("proof-chain-m-res", "false")]) [*]

-- Every clause over three atoms, so that the resolvents repeat literals.
theorem allClauses (p q r : Prop) (h₁ : p ∨ q ∨ r) (h₂ : p ∨ q ∨ ¬r) (h₃ : p ∨ ¬q ∨ r)
    (h₄ : p ∨ ¬q ∨ ¬r) (h₅ : ¬p ∨ q ∨ r) (h₆ : ¬p ∨ q ∨ ¬r) (h₇ : ¬p ∨ ¬q ∨ r) :
    ¬(¬p ∨ ¬q ∨ ¬r) := by
  smt [*]

theorem allClausesSeparate (p q r : Prop) (h₁ : p ∨ q ∨ r) (h₂ : p ∨ q ∨ ¬r) (h₃ : p ∨ ¬q ∨ r)
    (h₄ : p ∨ ¬q ∨ ¬r) (h₅ : ¬p ∨ q ∨ r) (h₆ : ¬p ∨ q ∨ ¬r) (h₇ : ¬p ∨ ¬q ∨ r) :
    ¬(¬p ∨ ¬q ∨ ¬r) := by
  smt (extraSolverOptions := [("proof-chain-m-res", "false")]) [*]

-- A literal that is itself a disjunction.
theorem nested (p q r s : Prop) (h₁ : (p ∨ q) = r) (h₂ : r ∨ s) (h₃ : ¬s) (h₄ : ¬p) : q := by
  smt [*]

theorem nestedSeparate (p q r s : Prop) (h₁ : (p ∨ q) = r) (h₂ : r ∨ s) (h₃ : ¬s) (h₄ : ¬p) :
    q := by
  smt (extraSolverOptions := [("proof-chain-m-res", "false")]) [*]

#print axioms pigeons
#print axioms pigeonsSeparate
#print axioms allClauses
#print axioms allClausesSeparate
#print axioms nested
#print axioms nestedSeparate

-- The kernel has no clause to normalize. (The proofs of `allClauses` have `ACI_NORM` steps, which
-- are not clausal and do normalize.)
run_meta do
  for thm in [``pigeons, ``pigeonsSeparate, ``nested, ``nestedSeparate] do
    if ← usesConst thm ``Lean.Data.AC.Context.eq_of_norm then
      Lean.logError m!"{thm} normalizes a clause in the kernel"
