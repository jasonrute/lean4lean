import Std
import Lean4Lean.Theory.Typing.Lemmas
import Lean4Lean.Theory.Typing.Env

namespace Lean4Lean
namespace VEnv

theorem addConsts_ordered' (env env' : VEnv) {cs : List VConstVal} :
    Ordered env → (∀ c ∈ cs, c.WF env) →
    cs.foldlM (fun env c => env.addConst c.name c.toVConstant) env = some env' →
    Ordered env' := by
  induction cs generalizing env env' with
  | nil => intro h _ h'; cases h'; exact h
  | cons c cs ih =>
    intro h hw hbind
    simp [Option.bind_eq_some_iff] at hbind
    obtain ⟨env₁, h₁, h₂⟩ := hbind
    have h_ord₁ : Ordered env₁ := .const h (hw c (.head _)) (n := c.name) h₁
    exact ih env₁ env' h_ord₁ (fun x hx =>
      (hw x (.tail _ hx)).mono (VEnv.addConst_le h₁)) h₂

theorem addInduct_WF (henv : Ordered env) (hdecl : decl.WF env)
    (henv' : addInduct env decl = some env') : Ordered env' := by
  rcases hdecl with ⟨hwt, hwc⟩
  have h_all_wf : ∀ c ∈ decl.allConsts, c.WF env := by
    intro c hc
    exact hwc c hc
  unfold addInduct at henv'
  exact addConsts_ordered' env env' henv h_all_wf henv'
