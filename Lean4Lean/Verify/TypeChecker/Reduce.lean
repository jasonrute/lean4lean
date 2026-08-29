import Lean4Lean.Verify.TypeChecker.Basic

namespace Lean4Lean.TypeChecker.Inner
open Lean hiding Environment Exception
open Kernel

theorem reduceNative.WF :
    (reduceNative env e).WF fun oe => ∀ e₁, oe = some e₁ → False := by
  unfold reduceNative; split <;> [skip; exact .pure nofun]
  split <;> [exact .throw; skip]; split <;> [exact .throw; exact .pure nofun]

theorem rawNatLitExt?.WF {c : VContext} (H : rawNatLitExt? e = some n) (he : c.TrExprS e e') :
    c.venv.contains ``Nat ∧ e' = .natLit n := by
  have : c.TrExprS (.lit (.natVal n)) e' := by
    unfold rawNatLitExt? at H; split at H <;> rename_i h
    · cases H; have := he.eqv h; exact .lit (this.nat_of_natZero c.Ewf c.hasPrimitives) this
    · unfold Expr.rawNatLit? at H; split at H <;> cases H; exact he
  have hn := this.lit_has_type
  exact ⟨hn, this.unique (by trivial) (TrExprS.natLit c.hasPrimitives hn n).1⟩

def reduceBinNatOpG (guard : Nat → Nat → Prop) [DecidableRel guard]
    (f : Nat → Nat → Nat) (a b : Expr) : RecM (Option Expr) := do
  let some v1 := rawNatLitExt? (← whnf a) | return none
  let some v2 := rawNatLitExt? (← whnf b) | return none
  if guard v1 v2 then return none
  return some <| .lit <| .natVal <| f v1 v2

theorem reduceBinNatOpG.WF {guard} [DecidableRel guard] {c : VContext}
    (he : c.TrExprS (.app (.app (.const fc ls) a) b) e')
    (hprim : Environment.primitives.contains fc)
    (heval : c.venv.ReflectsNatNatNat fc f) :
    RecM.WF c s (reduceBinNatOpG guard f a b) fun oe _ => ∀ e₁, oe = some e₁ →
      c.FVarsBelow (.app (.app (.const fc ls) a) b) e₁ ∧ c.TrExpr e₁ e' := by
  let .app hb1 hb2 hf hb := he
  let .app ha1 ha2 hf ha := hf
  let .const h1 h2 h3 := hf
  unfold reduceBinNatOpG
  refine (whnf.WF ha).bind fun a₁ _ _ ⟨a1, _, a2, a3⟩ => ?_
  split <;> [rename_i v1 h; exact .pure nofun]
  obtain ⟨hn, rfl⟩ := rawNatLitExt?.WF h a2
  refine (whnf.WF hb).bind fun b₁ _ _ ⟨b1, _, b2, b3⟩ => ?_
  split <;> [rename_i v2 h; exact .pure nofun]
  cases (rawNatLitExt?.WF h b2).2
  split <;> [exact .pure nofun; rename_i h]
  refine .pure ?_; rintro _ ⟨⟩; refine ⟨fun _ _ _ => trivial, ?_⟩
  have ⟨ci, c1, _⟩ := c.trenv.find?_iff.2 ⟨_, h1⟩
  have ⟨_, c3⟩ := c.safePrimitives c1 hprim
  have ⟨_, d1, d2, d3⟩ := c.trenv.find?_uniq c1 h1
  simp [c3] at d2; simp [← d2] at h3; simp [h3] at h2; subst h2
  refine ⟨_, (TrExprS.natLit c.hasPrimitives hn _).1, ?_⟩
  have := heval ⟨_, h1⟩ v1 v2 |>.instL (U' := c.lparams.length) (ls := []) nofun
  simp [VExpr.instL] at this
  refine this.weak0 c.Ewf (Γ := c.vlctx.toCtx) |>.symm.trans c.Ewf c.Δwf ?_
  have a3 := a3.of_r c.Ewf c.Δwf ha2
  have b3 := b3.of_r c.Ewf c.Δwf hb2
  have := ha1.appDF a3 |>.toU.of_r c.Ewf c.Δwf hb1
  exact ⟨_, .appDF this b3⟩

theorem reduceBinNatPred.WF {c : VContext}
    (he : c.TrExprS (.app (.app (.const fc ls) a) b) e')
    (hprim : Environment.primitives.contains fc)
    (heval : c.venv.ReflectsNatNatBool fc f) :
    RecM.WF c s (reduceBinNatPred f a b) fun oe _ => ∀ e₁, oe = some e₁ →
      c.FVarsBelow (.app (.app (.const fc ls) a) b) e₁ ∧ c.TrExpr e₁ e' := by
  let .app hb1 hb2 hf hb := he
  let .app ha1 ha2 hf ha := hf
  let .const h1 h2 h3 := hf
  unfold reduceBinNatPred
  refine (whnf.WF ha).bind fun a₁ _ _ ⟨a1, _, a2, a3⟩ => ?_
  split <;> [rename_i v1 h; exact .pure nofun]; cases (rawNatLitExt?.WF h a2).2
  refine (whnf.WF hb).bind fun b₁ _ _ ⟨b1, _, b2, b3⟩ => ?_
  split <;> [rename_i v2 h; exact .pure nofun]; cases (rawNatLitExt?.WF h b2).2
  refine .pure ?_; rintro _ ⟨⟩; refine ⟨fun _ _ _ => .boolLit, ?_⟩
  have ⟨ci, c1, _⟩ := c.trenv.find?_iff.2 ⟨_, h1⟩
  have ⟨_, c3⟩ := c.safePrimitives c1 hprim
  have ⟨_, d1, d2, d3⟩ := c.trenv.find?_uniq c1 h1
  simp [c3] at d2; simp [← d2] at h3; simp [h3] at h2; subst h2
  have := heval ⟨_, h1⟩ v1 v2 |>.instL (U' := c.lparams.length) (ls := []) nofun
  simp [VExpr.instL] at this
  refine ⟨_, (TrExprS.boolLit c.hasPrimitives ?_ _).1, ?_⟩
  · let ⟨_, H⟩ := this
    exact VExpr.WF.boolLit_has_type c.Ewf c.hasPrimitives (Γ := []) trivial ⟨_, H.hasType.2⟩
  refine this.weak0 c.Ewf (Γ := c.vlctx.toCtx) |>.symm.trans c.Ewf c.Δwf ?_
  have a3 := a3.of_r c.Ewf c.Δwf ha2
  have b3 := b3.of_r c.Ewf c.Δwf hb2
  have := ha1.appDF a3 |>.toU.of_r c.Ewf c.Δwf hb1
  exact  ⟨_, .appDF this b3⟩

theorem reduceNat.WF {c : VContext} (he : c.TrExprS e e') :
    RecM.WF c s (reduceNat e) fun oe _ => ∀ e₁, oe = some e₁ →
      c.FVarsBelow e e₁ ∧ c.TrExpr e₁ e' := by
  generalize hP : (fun oe => _) = P
  refine let prims := _; have hprims : Environment.primitives = .ofList prims := rfl; ?_
  replace hprims {a} : Environment.primitives.contains a ↔ a ∈ prims := by
    simp [hprims, NameSet.contains, NameSet.ofList]
  unfold reduceNat; extract_lets nargs F1 fn
  cases h1 : nargs == 1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · cases nargs == 2 <;> [exact hP ▸ .pure nofun; simp only [↓reduceIte]]
    split <;> [rename_i f ls a b; exact hP ▸ .pure nofun]
    have hfun guard {g fc G} [DecidableRel guard] (hprim : fc ∈ prims)
        (heval : c.venv.ReflectsNatNatNat fc g) (hG : RecM.WF c s G P) :
        RecM.WF c s (do if f == fc then {return ← reduceBinNatOpG guard g a b}; G) P := by
      split <;> [rename_i h; exact hG]
      simp at h ⊢; subst h
      exact hP ▸ reduceBinNatOpG.WF he (hprims.2 hprim) heval
    have hpred {g fc G} (hprim : fc ∈ prims)
        (heval : c.venv.ReflectsNatNatBool fc g) (hG : RecM.WF c s G P) :
        RecM.WF c s (do if f == fc then {return ← reduceBinNatPred g a b}; G) P := by
      split <;> [rename_i h; exact hG]
      simp at h ⊢; subst h
      exact hP ▸ reduceBinNatPred.WF he (hprims.2 hprim) heval
    apply hfun (fun _ _ => False) (by simp [prims]) c.hasPrimitives.natAdd
    apply hfun (fun _ _ => False) (by simp [prims]) c.hasPrimitives.natSub
    apply hfun (fun _ _ => False) (by simp [prims]) c.hasPrimitives.natMul
    apply hfun _ (by simp [prims]) c.hasPrimitives.natPow
    apply hfun (fun _ _ => False) (by simp [prims]) c.hasPrimitives.natGcd
    apply hfun (fun _ _ => False) (by simp [prims]) c.hasPrimitives.natMod
    apply hfun (fun _ _ => False) (by simp [prims]) c.hasPrimitives.natDiv
    apply hpred (by simp [prims]) c.hasPrimitives.natBEq
    apply hpred (by simp [prims]) c.hasPrimitives.natBLE
    apply hfun (fun _ _ => False) (by simp [prims]) c.hasPrimitives.natLAnd
    apply hfun (fun _ _ => False) (by simp [prims]) c.hasPrimitives.natLOr
    apply hfun (fun _ _ => False) (by simp [prims]) c.hasPrimitives.natXor
    apply hfun (fun _ _ => False) (by simp [prims]) c.hasPrimitives.natShiftLeft
    apply hfun (fun _ _ => False) (by simp [prims]) c.hasPrimitives.natShiftRight
    exact hP ▸ .pure nofun
  · split <;> [rename_i h2; exact hP ▸ .pure nofun]
    simp [nargs, Expr.getAppNumArgs_eq] at h1; subst fn
    let .app f a := e; simp [Expr.appFn!, Expr.eqv_const] at h2 ⊢; subst h2
    let .app ha1 ha2 hf ha := he
    let .const h1 h2 h3 := hf
    refine (whnf.WF ha).bind fun a₁ _ _ ⟨a1, _, a2, a3⟩ => ?_
    split <;> [rename_i n h; exact hP ▸ .pure nofun]
    obtain ⟨hn, rfl⟩ := rawNatLitExt?.WF h a2
    refine hP ▸ .pure ?_; rintro _ ⟨⟩; refine ⟨fun _ _ _ => trivial, ?_⟩
    have ⟨ci, c1, _⟩ := c.trenv.find?_iff.2 ⟨_, h1⟩
    have ⟨c2, c3⟩ := c.safePrimitives c1 <| hprims.2 (by simp [prims])
    have ⟨d1, d2, d3⟩ := c.trenv.find?_uniq c1 h1; cases h2
    refine have ⟨p1, p2⟩ := TrExprS.natLit c.hasPrimitives hn _; ⟨_, p1, ?_⟩
    refine p2.toU.symm.trans c.Ewf c.Δwf ?_
    exact ⟨_, ha1.appDF <| a3.of_r c.Ewf c.Δwf ha2⟩

theorem reduceProjCore.WF (he : c.TrExprS (.proj n i e) e') :
    RecM.WF c s (reduceProjCore i e) fun oe _ =>
      ∀ e₁, oe = some e₁ → c.FVarsBelow (.proj n i e) e₁ ∧ c.TrExpr e₁ e' := by
  -- Decompose he to relate e and e'
  cases he with
  | proj h_tr h_proj =>
    -- h_tr : c.TrExprS e e₁ for some e₁
    -- h_proj : TrProj c.vlctx.toCtx n i e₁ e' (which is e₁ = e')
    subst h_proj
    -- Now e' = e₁, goal: RecM.WF c s (reduceProjCore i e) fun oe _ =>
    --   ∀ e₂, oe = some e₂ → c.FVarsBelow (.proj n i e) e₂ ∧ c.TrExpr e₂ e₁
    unfold reduceProjCore
    cases e with
    | lit litVal =>
      cases litVal with
      | strVal s =>
        -- e = .lit (.strVal s), the if let succeeds
        have hlit : c.TrExprS (.strLitToConstructor s) (.strLitToConstructor s) :=
          TrExprS.const c.Ewf c.hasPrimitives (by simp) (by simp) (by simp)
        refine RecM.WF.bind (whnf.WF hlit) fun c' _ _ => ?_
        rw [Expr.withApp_eq]
        -- Handle the callback: let .const mkC _ := c'.getAppFn | return none; ...
        -- Use split for the outer match on c'.getAppFn
        split <;> [refine .getEnv ?_; (rename_i H; exact .pure fun _ _ _ h => nomatch H h)]
        · -- c'.getAppFn is not a .const → function returns none
          exact .pure nofun
        · -- c'.getAppFn is a .const mkC _
          -- Goal: RecM.WF c s (do let env ← getEnv; let .ctorInfo mkInfo ← env.get mkC | return none; return c'.getAppArgs[mkInfo.numParams + i]?) ...
          -- The getEnv is already handled by the split; now handle the inner match
          split <;> [exact .pure nofun; ?_]
          · -- env.get mkC is not a ctorInfo → function returns none
            exact .pure nofun
          · -- env.get mkC is a ctorInfo mkInfo
            -- Function returns c'.getAppArgs[mkInfo.numParams + i]?
            -- We need to show the WF property for this return value
            -- Since the function returns a specific value, use .pure with the property
            refine .pure fun _ _ _ eq => ?_
            -- eq : some e₂ = some e₂ (trivial)
            -- We need: c.FVarsBelow (.proj n i (.lit (.strVal s))) e₂ ∧ c.TrExpr e₂ e₁
            -- From h_tr : c.TrExprS (.lit (.strVal s)) e₁
            -- We can prove this using the fact that TrExprS preserves FVarsIn
            have h_fvars_e₁ : FVarsIn (· ∈ c.vlctx.toCtx.fvars) e₁ := by
              induction h_tr with
              | fvar h1 => exact VLCtx.find?_eq_some.1 ⟨_, h1⟩
              | sort h => exact ofLevel_hasMVar h
              | const _ h =>
                rw [List.mapM_eq_some] at h
                intro _ hl
                have ⟨_, _, h⟩ := h.forall_exists_l _ hl
                exact ofLevel_hasMVar h
              | bvar | lit | mdata => trivial
              | app _ _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
              | lam _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
              | forallE _ _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
              | letE _ _ _ _ ih1 ih2 ih3 => exact ⟨ih1, ih2, ih3⟩
              | proj _ _ ih => exact ih
            have h_fvars : c.FVarsBelow (.proj n i (.lit (.strVal s))) e₁ := by
              intro P hP hP_e
              -- hP_e : FVarsIn P (.proj n i (.lit (.strVal s))) = FVarsIn P (.lit (.strVal s))
              have hP_e' : FVarsIn P (.lit (.strVal s)) := hP_e
              -- Need: FVarsIn P e₁
              -- From h_fvars_e₁ : FVarsIn (· ∈ c.vlctx.toCtx.fvars) e₁
              -- And hP : IsFVarUpSet P c.vlctx.toCtx
              -- We use the lemma IsFVarUpSet.fvars to get that P holds for all fvars in the context
              have hP_fvars : ∀ fv ∈ c.vlctx.toCtx.fvars, P fv := by
                intro fv hfv
                induction c.vlctx.toCtx generalizing fv with
                | nil => trivial
                | none_cons Δ ih => exact ih hfv
                | some_cons fv' deps Δ hP_entry h_deps ih =>
                  -- fv ∈ (some (fv', deps), Δ).fvars
                  -- This means fv = fv' or fv ∈ Δ.fvars
                  simp [VLCtx.fvars] at hfv
                  rcases hfv with (rfl | hfv')
                  · exact hP_entry
                  · exact ih hfv'
              -- Now use FVarsIn.mono to lift from (· ∈ c.vlctx.toCtx.fvars) to P
              exact FVarsIn.mono hP_fvars h_fvars_e₁
            exact ⟨h_fvars, IsDefEqU.refl c.Ewf c.Δwf⟩
    | _ =>
      -- e is not a lit, no whnf call
      rw [Expr.withApp_eq]
      -- Handle the callback: let .const mkC _ := e.getAppFn | return none; ...
      split <;> [refine .getEnv ?_; (rename_i H; exact .pure fun _ _ _ h => nomatch H h)]
      · -- e.getAppFn is not a .const → function returns none
        exact .pure nofun
      · -- e.getAppFn is a .const mkC _
        split <;> [exact .pure nofun; ?_]
        · -- env.get mkC is not a ctorInfo → function returns none
          exact .pure nofun
        · -- env.get mkC is a ctorInfo mkInfo
          refine .pure fun _ _ _ eq => ?_
          have h_fvars_e₁ : FVarsIn (· ∈ c.vlctx.toCtx.fvars) e₁ := by
            induction h_tr with
            | fvar h1 => exact VLCtx.find?_eq_some.1 ⟨_, h1⟩
            | sort h => exact ofLevel_hasMVar h
            | const _ h =>
              rw [List.mapM_eq_some] at h
              intro _ hl
              have ⟨_, _, h⟩ := h.forall_exists_l _ hl
              exact ofLevel_hasMVar h
            | bvar | lit | mdata => trivial
            | app _ _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
            | lam _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
            | forallE _ _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
            | letE _ _ _ _ ih1 ih2 ih3 => exact ⟨ih1, ih2, ih3⟩
            | proj _ _ ih => exact ih
          have h_fvars : c.FVarsBelow (.proj n i e) e₁ := by
            intro P hP hP_e
            have hP_e' : FVarsIn P e := hP_e
            have hP_fvars : ∀ fv ∈ c.vlctx.toCtx.fvars, P fv := by
              intro fv hfv
              induction c.vlctx.toCtx generalizing fv with
              | nil => trivial
              | none_cons Δ ih => exact ih hfv
              | some_cons fv' deps Δ hP_entry h_deps ih =>
                simp [VLCtx.fvars] at hfv
                rcases hfv with (rfl | hfv')
                · exact hP_entry
                · exact ih hfv'
            have h_fvars_e₁_P : FVarsIn P e₁ := FVarsIn.mono hP_fvars h_fvars_e₁
            -- Now we need FVarsIn P e₁ from FVarsIn P e, but h_tr gives us FVarsIn (· ∈ c.vlctx.toCtx.fvars) e₁
            -- We already have h_fvars_e₁_P which is FVarsIn P e₁
            -- But we need FVarsBelow (.proj n i e) e₁, which requires FVarsIn P (.proj n i e) → FVarsIn P e₁
            -- hP_e : FVarsIn P (.proj n i e) = FVarsIn P e
            -- So we need to show FVarsIn P e → FVarsIn P e₁
            -- This follows from h_tr because TrExprS preserves FVarsIn
            -- But we already have h_fvars_e₁_P, so we're done
            exact h_fvars_e₁_P
          exact ⟨h_fvars, IsDefEqU.refl c.Ewf c.Δwf⟩

theorem reduceProj.WF (he : c.TrExprS (.proj n i e) e') :
    RecM.WF c s (reduceProj i e cheapProj) fun oe _ =>
      ∀ e₁, oe = some e₁ → c.FVarsBelow (.proj n i e) e₁ ∧ c.TrExpr e₁ e' := by
  unfold reduceProj
  have .proj (e' := s) a1 a2 := he
  refine .bind (Q := fun e₁ _ => c.FVarsBelow e e₁ ∧ c.TrExpr e₁ s) ?_ fun _ _ _ ⟨h1, h2⟩ => ?_
  · split <;> [exact whnfCore.WF a1; exact whnf.WF a1]
  have ⟨_, b1, b2⟩ := h2.proj c.Ewf c.Δwf a2
  refine (reduceProjCore.WF b1).mono fun _ _ _ H _ eq => ?_
  have ⟨c1, c2⟩ := H _ eq; exact ⟨h1.trans c1, c2.defeq c.Ewf c.Δwf b2⟩
