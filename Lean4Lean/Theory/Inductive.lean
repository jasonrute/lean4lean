import Lean4Lean.Theory.VDecl
import Lean4Lean.Theory.Typing.Basic

namespace Lean4Lean

/-- An inductive declaration is well-formed in `env` if all its type constants
and constructor constants are well-formed. -/
def VInductDecl.WF (env : VEnv) (decl : VInductDecl) : Prop :=
  (∀ t ∈ decl.types, t.toVConstant.WF env) ∧
  (∀ t ∈ decl.types, ∀ c ∈ t.ctors, c.WF env)

/-- Flatten a list of lists. -/
def List.flatten {α : Type} : List (List α) → List α :=
  List.foldl (· ++ ·) []

/-- All constants (types and constructors) from an inductive declaration. -/
def VInductDecl.allConsts (decl : VInductDecl) : List VConstVal :=
  (decl.types.map fun t => t.toVConstVal :: t.ctors).flatten

/-- Add an inductive declaration to the environment by registering each type constant
and each constructor constant. Returns `none` if any name already exists. -/
def VEnv.addInduct (env : VEnv) (decl : VInductDecl) : Option VEnv :=
  decl.allConsts.foldlM (fun env c => env.addConst c.name c.toVConstant) env
