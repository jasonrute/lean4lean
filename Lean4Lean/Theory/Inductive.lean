import Lean4Lean.Theory.VDecl
import Lean4Lean.Theory.Typing.Basic

namespace Lean4Lean

/-- All constants (type declarations and constructors) in an inductive declaration. -/
def VInductDecl.allConsts (decl : VInductDecl) : List VConstVal :=
  let types : List VConstVal := decl.types.map VInductiveType.toVConstVal
  let ctors : List VConstVal := (decl.types.map (fun t => t.ctors)).foldl (· ++ ·) []
  types ++ ctors

def VInductDecl.WF (env : VEnv) (decl : VInductDecl) : Prop :=
  (∀ c ∈ decl.allConsts, env.constants c.name = none) ∧
  (∀ c ∈ decl.allConsts, VConstant.WF env c.toVConstant)

def VEnv.addInduct (env : VEnv) (decl : VInductDecl) : Option VEnv :=
  decl.allConsts.foldlM (fun env c => env.addConst c.name c.toVConstant) env
