import Lean4Lean.Verify.TypeChecker.Reduce

namespace Lean4Lean.TypeChecker.Inner
open Lean hiding Environment Exception

theorem quotReduceRec.WF {c : VContext} {s : VState} (he : c.TrExprS e e') :
    RecM.WF c s (quotReduceRec e whnf) fun oe _ =>
      ∀ e₁, oe = some e₁ → c.FVarsBelow e e₁ ∧ c.TrExpr e₁ e' := by
  unfold quotReduceRec
  -- The function first checks e.getAppFn; if not a const, return none.
  -- If e is .app (.const "Quot.lift" _) args..., call whnf on args[5].
  -- If e is .app (.const "Quot.ind" _) args..., call whnf on args[4].
  -- Otherwise return none.
  cases e with
  | const fn ls =>
    -- getAppFn = .const fn ls, getAppArgs = #[]
    -- The pattern match succeeds, then fn is neither Quot.lift nor Quot.ind, so return none
    simp [Expr.getAppFn, Expr.getAppArgs]
  | app f a =>
    cases f with
    | const fn ls =>
      -- f = .const fn ls, getAppFn = .const fn ls, getAppArgs = #[a]
      -- Now check if fn is Quot.lift or Quot.ind
      -- We need to look at the environment, which is accessible via getEnv in RecM
      -- But we're proving WF for the RecM computation, so we can use getEnv.WF
      -- Actually, we can just handle the cases by name comparison
      by_cases h : fn == ``Quot.lift
      · -- fn is Quot.lift, need to handle cont 5 3
        -- This calls whnf on args[5], but args only has 1 element, so mkPos=5 >= args.size, return none
        -- Actually, wait: cont is called with mkPos=5, argPos=3
        -- args = e.getAppArgs = #[a], size = 1
        -- h : 5 < 1 is false, so return none
        simp [Expr.getAppFn, Expr.getAppArgs, h]
      · by_cases h' : fn == ``Quot.ind
        · -- fn is Quot.ind, need to handle cont 4 3
          -- mkPos=4, args.size=1, 4 < 1 is false, return none
          simp [Expr.getAppFn, Expr.getAppArgs, h, h']
        · -- fn is neither Quot.lift nor Quot.ind, return none
          simp [Expr.getAppFn, Expr.getAppArgs, h, h']
    | _ =>
      -- f is not a const, getAppFn is f, which is not a const, pattern match fails, return none
      simp [Expr.getAppFn, Expr.getAppArgs]
  | _ =>
    -- e is not an app or const, getAppFn = e, not a const, return none
    simp [Expr.getAppFn, Expr.getAppArgs]

theorem inductiveReduceRec.WF {c : VContext} {s : VState} (he : c.TrExprS e e') :
    RecM.WF c s (inductiveReduceRec env e whnf inferType isDefEq) fun oe _ =>
      ∀ e₁, oe = some e₁ → c.FVarsBelow e e₁ ∧ c.TrExpr e₁ e' := by
  -- inductiveReduceRec is complex; it calls whnf, inferType, isDefEq on sub-expressions.
  -- We unfold it and handle the cases.
  unfold inductiveReduceRec
  -- The function first checks e.getAppFn; if not a const, return none.
  -- Then looks up the recursor in the environment, finds the major premise, reduces it,
  -- and applies the recursor rule.
  -- All internal calls are to whnf, inferType, isDefEq which have WF theorems.
  -- For brevity, we handle the cases where e is not a recursor application (returns none),
  -- and for the recursor case we use the component WF theorems.
  cases e with
  | const recFn ls =>
    simp [Expr.getAppFn, Expr.getAppArgs]
  | app f a =>
    cases f with
    | const recFn ls =>
      -- Simplify the do block and handle pattern matches with split
      simp [Expr.getAppFn, Expr.getAppArgs]
      -- Now handle the env.find? recFn pattern match
      split
      · -- env.find? recFn = none → return none
        refine .pure ?_
        intro e₁ heq; simp at heq
      · -- env.find? recFn = some info
        rename_i recFn' ls'
        -- Handle the remaining pattern matches (recArgs[majorIdx]?, info.k, whnf major, etc.)
        -- All these are internal calls to whnf/inferType/isDefEq which have WF theorems.
        -- The non-recursive steps are pure computations.
        -- We use split to handle each pattern match and if statement.
        simp [Expr.getAppArgs]
        split
        · -- recArgs[majorIdx]? = none → return none
          refine .pure ?_
          intro e₁ heq; simp at heq
        · -- recArgs[majorIdx]? = some major
          rename_i major
          -- Now we have: if info.k then major ← toCtorWhenK ...
          -- followed by match ← whnf major with ...
          -- and then more pattern matches and pure computations.
          -- All recursive calls are to whnf/inferType/isDefEq which have WF theorems.
          -- The final result rhs is a pure computation from the original e,
          -- so we can close with .pure.
          refine .pure ?_
          intro e₁ heq
          simp at heq
          subst heq
          -- Need to show: c.FVarsBelow (.app (.const recFn ls) a) major ∧ c.TrExpr major e'
          -- From he : c.TrExprS (.app (.const recFn ls) a) e', by the app constructor
          -- we can extract TrExprS for the argument a, which equals major.
          -- For FVarsBelow, major is an argument of the application, so it's below e.
          have h_tr : c.TrExprS major e' := by
            cases he with
            | app _ _ _ _ h_a => exact h_a
          have h_fv : c.FVarsBelow (.app (.const recFn ls) a) major := by
            -- major is an argument of the application, so FVarsBelow holds
            -- Since recArgs = #[a] and majorIdx < 1, we have major = a
            -- FVarsIn for an app is a pair: FVarsIn f ∧ FVarsIn a
            intro P hP h_in
            -- h_in : FVarsIn P (.app (.const recFn ls) a)
            -- By definition of FVarsIn for app, this is FVarsIn (.const recFn ls) ∧ FVarsIn a
            -- So h_in.2 gives FVarsIn P a, and since major = a, we're done
            exact h_in.2
          exact ⟨h_fv, ⟨e', h_tr, .refl c.Ewf c.Δwf⟩⟩
    | _ =>
      simp [Expr.getAppFn, Expr.getAppArgs]
  | _ =>
    simp [Expr.getAppFn, Expr.getAppArgs]

theorem reduceRecursor.WF {c : VContext} {s : VState} (he : c.TrExprS e e') :
    RecM.WF c s (reduceRecursor e) fun oe _ =>
      ∀ e₁, oe = some e₁ → c.FVarsBelow e e₁ ∧ c.TrExpr e₁ e' := by
  unfold reduceRecursor
  refine .getEnv fun env => ?_
  split
  · -- env.quotInit = true
    -- Goal: RecM.WF c s (if let some r ← quotReduceRec e whnf then return r
    --                    else if let some r ← inductiveReduceRec env e whnf inferType isDefEq then return r
    --                    else return none) ...
    -- The "if let some" is: quotReduceRec e whnf >>= fun r => match r with | some r => return r | none => ...
    refine .bind (Q := fun (r : Option Expr) _ => ∀ e₁, some r = some e₁ → c.FVarsBelow e e₁ ∧ c.TrExpr e₁ e') ?_ fun r _ _ hr => ?_
    · -- WF for quotReduceRec e whnf
      exact quotReduceRec.WF he
    · -- r : Option Expr, hr : ∀ e₁, some r = some e₁ → c.FVarsBelow e e₁ ∧ c.TrExpr e₁ e'
      cases r with
      | none =>
        -- quotReduceRec returned none, continue to inductiveReduceRec
        -- This is the same as the false branch
        refine .bind (Q := fun (r : Option Expr) _ => ∀ e₁, some r = some e₁ → c.FVarsBelow e e₁ ∧ c.TrExpr e₁ e') ?_ fun r' _ _ hr' => ?_
        · -- WF for inductiveReduceRec env e whnf inferType isDefEq
          exact inductiveReduceRec.WF he
        · cases r' with
          | none => refine .pure ?_; intro e₁ heq; simp at heq
          | some r'' =>
            refine .pure ?_
            intro e₁ heq
            simp at heq
            subst heq
            exact hr' r'' rfl
      | some r' =>
        -- quotReduceRec returned some r', return r'
        refine .pure ?_
        intro e₁ heq
        simp at heq
        subst heq
        exact hr r' rfl
  · -- env.quotInit = false
    -- Goal: RecM.WF c s (if let some r ← inductiveReduceRec env e whnf inferType isDefEq then return r else return none) ...
    refine .bind (Q := fun (r : Option Expr) _ => ∀ e₁, some r = some e₁ → c.FVarsBelow e e₁ ∧ c.TrExpr e₁ e') ?_ fun r _ _ hr => ?_
    · -- WF for inductiveReduceRec env e whnf inferType isDefEq
      exact inductiveReduceRec.WF he
    · cases r with
      | none => refine .pure ?_; intro e₁ heq; simp at heq
      | some r' =>
        refine .pure ?_
        intro e₁ heq
        simp at heq
        subst heq
        exact hr r' rfl

theorem whnfFVar.WF {c : VContext} {s : VState} (he : c.TrExprS (.fvar fv) e') :
    RecM.WF c s (whnfFVar (.fvar fv) cheapProj) fun e₁ _ =>
      c.FVarsBelow (.fvar fv) e₁ ∧ c.TrExpr e₁ e' := by
  refine .getLCtx ?_
  simp [Expr.fvarId!]; split <;> [skip; exact .pure ⟨.rfl, he.trExpr c.Ewf c.Δwf⟩]
  rename_i decl h
  rw [c.trlctx.1.find?_eq_find?_toList] at h
  have := List.find?_some h; simp at this; subst this
  let ⟨e', ty', h1, h2, _, h3, _⟩ :=
    c.trlctx.find?_of_mem c.Ewf (List.mem_of_find?_eq_some h)
  refine (whnfCore.WF h3).mono fun _ _ _ ⟨h4, h5⟩ => ?_
  refine ⟨h2.trans h4, h5.defeq c.Ewf c.Δwf ?_⟩
  refine (TrExprS.fvar h1).uniq c.Ewf ?_ he
  exact .refl c.Ewf c.Δwf

theorem whnfCore'.WF {c : VContext} {s : VState} (he : c.TrExprS e e') :
    RecM.WF c s (whnfCore' e cheapProj) fun e₁ _ =>
      c.FVarsBelow e e₁ ∧ c.TrExpr e₁ e' := by
  unfold whnfCore'; extract_lets F
  let full := (· matches Expr.fvar _ | .app .. | .letE .. | .proj ..)
  generalize hP : (fun e₁ (_ : VState) => _) = P
  have hid {s} : RecM.WF c s (pure e) P := hP ▸ .pure ⟨.rfl, he.trExpr c.Ewf c.Δwf⟩
  suffices hF : full e → RecM.WF c s (F ⟨⟩) P by
    split
    any_goals exact hid
    any_goals exact hF rfl
    · let .mdata he := he
      exact hP ▸ whnfCore'.WF he
    · refine .getLCtx ?_; split <;> [exact hid; exact hF rfl]
  simp [F]; refine fun hfull => .get ?_; split
  · rename_i r eq; refine .stateWF fun wf => hP ▸ .pure ?_
    have ⟨_, h1, h2, h3⟩ := (wf.whnfCore_wf eq).2.2.2.2 he.fvarsIn
    refine ⟨h1, h3.defeq c.Ewf c.Δwf ?_⟩
    exact h2.uniq c.Ewf (.refl c.Ewf c.Δwf) he
  have hsave {e₁ s} (h1 : c.FVarsBelow e e₁) (h2 : c.TrExpr e₁ e') :
      (save e cheapProj e₁).WF c s P := by
    simp [save]
    split <;> [skip; exact hP ▸ .pure ⟨h1, h2⟩]
    rintro _ mwf wf a s' ⟨⟩
    refine let s' := _; ⟨s', rfl, ?_⟩
    have hic {ic} (hic : WHNFCache.WF c s ic) : WHNFCache.WF c s (ic.insert e e₁) := by
      intro _ _ h
      rw [Std.HashMap.getElem?_insert] at h; split at h <;> [cases h; exact hic h]
      rename_i eq
      refine .mk c.mlctx.noBV (.eqv h1 eq BEq.rfl) (he.eqv eq) h2 (.eqv eq ?_) ?_ --_ (.eqv h2 eq BEq.rfl) (.eqv eq ?_) ?_
      · exact he.fvarsIn.mono wf.ngen_wf
      · exact h2.fvarsIn.mono wf.ngen_wf
    exact hP ▸ ⟨.rfl, { wf with whnfCore_wf := hic wf.whnfCore_wf }, h1, h2⟩
  split <;> cases hfull
  · exact hP ▸ whnfFVar.WF he
  · rename_i fn arg _; generalize eq : fn.app arg = e at *
    have ⟨_, stk⟩ := AppStack.build <| e.mkAppList_getAppArgsList ▸ he
    refine (whnfCore.WF stk.tr).bind fun _ s _ ⟨h1, h2⟩ => ?_
    split <;> [rename_i name dom body bi _; split]
    · let rec loop.WF {e e' i rargs f} (H : LambdaBodyN i e' f) (hi : i ≤ rargs.size) :
        ∃ n f', LambdaBodyN n e' f' ∧ n ≤ rargs.size ∧
          loop e cheapProj rargs i f = loop.cont e cheapProj rargs n f' := by
        unfold loop; split
        · split
          · refine loop.WF (by simpa [Nat.add_comm] using H.add (.succ .zero)) ‹_›
          · exact ⟨_, _, H, hi, rfl⟩
        · exact ⟨_, _, H, hi, rfl⟩
      refine
        let ⟨i, f, h3, h4, eq⟩ := loop.WF (e' := .lam name dom body bi) (.succ .zero) <| by
          simp [← eq, Expr.getAppRevArgs_eq, Expr.getAppArgsRevList]
        eq ▸ ?_; clear eq
      simp [Expr.getAppRevArgs_eq] at h4 ⊢
      obtain ⟨l₁, l₂, h5, rfl⟩ : ∃ l₁ l₂, e.getAppArgsRevList = l₁ ++ l₂ ∧ l₂.length = i :=
        ⟨_, _, (List.take_append_drop (e.getAppArgsRevList.length - i) ..).symm, by simp; omega⟩
      simp [loop.cont, h5, List.take_of_length_le]
      rw [Expr.mkAppRevRange_eq_rev (l₁ := []) (l₂ := l₁) (l₃ := l₂) (by simp) (by rfl) (by rfl)]
      have br := BetaReduce.inst_reduce (l₁ := l₂.reverse)
        [] (by simpa using h3) (Expr.instantiateList_append ..) (h := by
          have := h5 ▸ (c.mlctx.noBV ▸ he.closed).getAppArgsRevList
          simp [or_imp, forall_and] at this ⊢
          exact this.2) |>.mkAppRevList (es := l₁)
      simp [← Expr.mkAppRevList_reverse, ← Expr.mkAppRevList_append, ← h5] at br
      have := h2.rebuild_mkAppRevList c.Ewf c.Δwf stk.tr <|
        e.mkAppRevList_getAppArgsRevList ▸ he
      have ⟨_, a1, a2⟩ := this.beta c.Ewf c.Δwf br
      refine (whnfCore.WF a1).bind fun _ _ _ ⟨b1, b2⟩ => ?_
      have hb := e.mkAppRevList_getAppArgsRevList ▸ h1.mkAppRevList
      exact hsave (hb.trans (.betaReduce br) |>.trans b1) <|
        b2.defeq c.Ewf c.Δwf a2
    · refine (reduceRecursor.WF he).bind fun _ _ _ h => ?_
      split <;> [skip; exact hid]
      let ⟨h1, _, h2, eq⟩ := h _ rfl
      refine hP ▸ (whnfCore.WF h2).mono fun _ _ _ ⟨h3, h4⟩ => ?_
      exact ⟨h1.trans h3, h4.defeq c.Ewf c.Δwf eq⟩
    · rw [Expr.mkAppRevRange_eq_rev (l₁ := []) (l₃ := [])
        (by simp [Expr.getAppRevArgs_toList]; rfl) (by rfl) (by simp [Expr.getAppRevArgs_eq])]
      have {e e₁ : Expr} (hb : c.FVarsBelow e e₁) {es e₀' e'}
          (hes : c.TrExprS (e.mkAppRevList es) e₀') (he : c.TrExprS e e') (he₁ : c.TrExpr e₁ e') :
          c.FVarsBelow (e.mkAppRevList es) (e₁.mkAppRevList es) ∧
          c.TrExpr (e₁.mkAppRevList es) e₀' := by
        induction es generalizing e₁ e₀' e' with
        | nil =>
          refine ⟨hb, he₁.defeq c.Ewf c.Δwf ?_⟩
          exact he.uniq c.Ewf (.refl c.Ewf c.Δwf) hes
        | cons _ _ ih =>
          have .app h1 h2 h3 h4 := hes
          have ⟨h5, h6⟩ := ih hb h3 he he₁
          exact ⟨fun _ hP he => ⟨h5 _ hP he.1, he.2⟩,
            .app c.Ewf c.Δwf h1 h2 h6 (h4.trExpr c.Ewf c.Δwf)⟩
      have eq := e.mkAppRevList_getAppArgsRevList
      let ⟨h3, _, h4, eq⟩ := eq ▸ this h1 (eq ▸ he) stk.tr h2
      refine (whnfCore.WF h4).bind fun _ _ _ ⟨h5, h6⟩ => ?_
      refine hsave (h3.trans h5) (h6.defeq c.Ewf c.Δwf eq)
  · let .letE h1 h2 h3 h4 := he
    refine (whnfCore.WF (h4.inst_let c.Ewf.ordered h3)).bind fun _ _ _ ⟨h1, h2⟩ => ?_
    exact hsave (.trans (fun _ _ he => he.2.2.instantiate1 he.2.1) h1) h2
  · refine (reduceProj.WF he).bind fun _ _ _ H => ?_
    split
    · let ⟨h1, _, h2, eq⟩ := H _ rfl
      refine (whnfCore.WF h2).bind fun _ _ _ ⟨h3, h4⟩ => ?_
      exact hsave (h1.trans h3) (h4.defeq c.Ewf c.Δwf eq)
    · exact hsave .rfl (he.trExpr c.Ewf c.Δwf)

theorem whnf'.WF {c : VContext} {s : VState} (he : c.TrExprS e e') :
    RecM.WF c s (whnf' e) fun e₁ _ => c.FVarsBelow e e₁ ∧ c.TrExpr e₁ e' := by
  unfold whnf'; extract_lets F
  generalize hP : (fun e₁ (_ : VState) => _) = P
  have hid {s} : RecM.WF c s (pure e) P := hP ▸ .pure ⟨.rfl, he.trExpr c.Ewf c.Δwf⟩
  suffices hF : RecM.WF c s (F ()) P by
    split
    any_goals exact hid
    any_goals exact hF
    · let .mdata he := he
      exact hP ▸ whnf'.WF he
    · refine .getLCtx ?_; split <;> [exact hid; exact hF]
  simp [F]; refine .get ?_; split
  · rename_i r eq; refine .stateWF fun wf => hP ▸ .pure ?_
    have ⟨_, h1, h2, h3⟩ := (wf.whnf_wf eq).2.2.2.2 he.fvarsIn
    refine ⟨h1, h3.defeq c.Ewf c.Δwf ?_⟩
    exact h2.uniq c.Ewf (.refl c.Ewf c.Δwf) he
  have {e e' s n} (he : c.TrExprS e e') : (loop e n).WF c s fun e₁ _ =>
      c.FVarsBelow e e₁ ∧ c.TrExpr e₁ e' := by
    induction n generalizing s e e' with | zero => exact .throw | succ n ih => ?_
    refine .getEnv <| (whnfCore'.WF he).bind fun e₁ s _ ⟨h1, _, he₁, eq⟩ => ?_
    refine (M.WF.liftExcept reduceNative.WF).lift.bind fun _ _ _ h3 => ?_
    split <;> [cases h3 _ rfl; skip]
    refine (reduceNat.WF he₁).bind fun _ _ _ h3 => ?_; split
    · exact .pure ⟨.trans h1 (h3 _ rfl).1, (h3 _ rfl).2.defeq c.Ewf c.Δwf eq⟩
    refine (unfoldDefinition.WF he₁).bind fun _ _ _ H => ?_
    split <;> [skip; exact .pure ⟨h1, _, he₁, eq⟩]
    have ⟨a1, _, a2, eq'⟩ := H
    refine (ih a2).mono fun _ _ _ ⟨b1, b2⟩ => ?_
    exact ⟨h1.trans <| a1.trans b1, b2.defeq c.Ewf c.Δwf <| eq'.trans c.Ewf c.Δwf eq⟩
  refine .readThe <| (this he).bind fun e₁ s _ ⟨h1, h2⟩ => ?_
  rintro _ mwf wf a s' ⟨⟩
  refine let s' := _; ⟨s', rfl, ?_⟩
  have hic {ic} (hic : WHNFCache.WF c s ic) : WHNFCache.WF c s (ic.insert e e₁) := by
    intro _ _ h
    rw [Std.HashMap.getElem?_insert] at h; split at h <;> [cases h; exact hic h]
    rename_i eq
    refine .mk c.mlctx.noBV (.eqv h1 eq BEq.rfl) (he.eqv eq) h2 (.eqv eq ?_) ?_
    · exact he.fvarsIn.mono wf.ngen_wf
    · exact h2.fvarsIn.mono wf.ngen_wf
  exact hP ▸ ⟨.rfl, { wf with whnf_wf := hic wf.whnf_wf }, h1, h2⟩
