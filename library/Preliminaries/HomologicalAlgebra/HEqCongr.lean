/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Tactic/HEqCongr.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public meta import Lean

/-!
# Heterogeneous equality of morphisms by congruence

## Main definitions

* `heq_congr`: closes a goal `HEq a b` for two morphisms that agree up to proofs and up to the
  form of their objects and categories.
* `heq_congr_full`: the same by congruence through every common head.
* `heq_split_map_comp`: replaces `G.map (f ≫ g)` by `G.map f ≫ G.map g` on the left of a
  heterogeneous equality.
-/

@[expose] public section

meta section

open Lean Meta Elab Tactic

namespace DCAG.HEqCongr

/-- The heads through which `heqByCongr` decomposes a morphism. -/
def structuralHeads : List Name :=
  [`CategoryTheory.Functor.map, `CategoryTheory.NatTrans.app,
    `CategoryTheory.CategoryStruct.comp, `CategoryTheory.Iso.hom, `CategoryTheory.Iso.inv]

/-- A proof of `HEq a b` for morphisms that agree up to proofs and up to the form of their objects
and categories, by congruence through the heads `structuralHeads` to the depth `fuel`; the rest is
left to `HEq.refl`. -/
def heqByCongrAux : Nat → Expr → Expr → MetaM Expr
  | 0, a, _ => mkHEqRefl a
  | fuel + 1, a, b => do
    if a == b then
      return ← mkHEqRefl a
    if ← isProof a then
      return mkApp4 (mkConst ``proof_irrel_heq) (← inferType a) (← inferType b) a b
    let fa := a.getAppFn
    let fb := b.getAppFn
    let n := a.getAppNumArgs
    if fa.isConst && fb.isConst && fa.constName! == fb.constName! && n == b.getAppNumArgs &&
        structuralHeads.contains fa.constName! && fa.constLevels! == fb.constLevels! then
      let thm ← mkHCongrWithArity fa n
      let as := a.getAppArgs
      let bs := b.getAppArgs
      let mut pf := thm.proof
      for i in [0:n] do
        match thm.argKinds[i]! with
        | .eq =>
          let ty ← inferType as[i]!
          let lvl ← getLevel ty
          let h ← heqByCongrAux fuel as[i]! bs[i]!
          pf := mkApp3 pf as[i]! bs[i]!
            (mkApp4 (mkConst ``eq_of_heq [lvl]) ty as[i]! bs[i]! h)
        | .heq => pf := mkApp3 pf as[i]! bs[i]! (← heqByCongrAux fuel as[i]! bs[i]!)
        | _ => pf := mkApp pf as[i]!
      return pf
    mkHEqRefl a

/-- The proof `heqByCongrAux` to the depth 256. -/
def heqByCongr (a b : Expr) : MetaM Expr :=
  heqByCongrAux 256 a b

/-- The congruence theorem for the head `f` and `n` arguments, from the cache if it is there. -/
def cachedHCongr (ccache : IO.Ref (Std.HashMap (Expr × Nat) CongrTheorem)) (f : Expr) (n : Nat) :
    MetaM CongrTheorem := do
  if let some t := (← ccache.get)[(f, n)]? then
    return t
  let t ← mkHCongrWithArity f n
  ccache.modify (·.insert (f, n) t)
  return t

/-- A proof of `HEq a b` for two applications with the same head and number of arguments, from
proofs `rec` for the arguments, and whether all of these are exact. -/
def heqOfArgs (ccache : IO.Ref (Std.HashMap (Expr × Nat) CongrTheorem))
    (rec : Expr → Expr → MetaM (Expr × Bool)) (a b : Expr) : MetaM (Expr × Bool) := do
  let n := a.getAppNumArgs
  let thm ← cachedHCongr ccache a.getAppFn n
  let info ← getFunInfoNArgs a.getAppFn n
  let mut pf := thm.proof
  let mut exact := true
  for i in [0:n], x in a.getAppArgs, y in b.getAppArgs do
    if thm.argKinds[i]! matches .eq | .heq then
      let (h, e) ← if x == y then pure (← mkHEqRefl x, true)
        else if (info.paramInfo[i]?.map (·.isProp)).getD false then
          pure (mkApp4 (mkConst ``proof_irrel_heq) (← inferType x) (← inferType y) x y, true)
        else rec x y
      exact := exact && e
      let ty ← inferType x
      let lvl ← getLevel ty
      pf := mkApp3 pf x y <| if thm.argKinds[i]! matches .eq then
        mkApp4 (mkConst ``eq_of_heq [lvl]) ty x y h else h
    else
      unless x == y do throwError "fixed argument differs"
      pf := mkApp pf x
  return (pf, exact)

/-- A proof of `HEq a b` by congruence through every application whose sides have the same head and
number of arguments, with a cache, and whether it closes every pair of subterms. -/
def heqFullAux (cache : IO.Ref (Std.HashMap (Expr × Expr) (Expr × Bool)))
    (ccache : IO.Ref (Std.HashMap (Expr × Nat) CongrTheorem)) :
    Nat → Expr → Expr → MetaM (Expr × Bool)
  | 0, a, _ => return (← mkHEqRefl a, false)
  | fuel + 1, a, b => do
    if a == b then
      return (← mkHEqRefl a, true)
    if let some r := (← cache.get)[(a, b)]? then
      return r
    let fa := a.getAppFn
    let fb := b.getAppFn
    let sameHead := (fa.isConst && fb.isConst && fa.constName! == fb.constName! &&
      fa.constLevels! == fb.constLevels!) || (fa.isFVar && fa == fb)
    let mut r := (← mkHEqRefl a, false)
    if sameHead && a.getAppNumArgs > 0 && a.getAppNumArgs == b.getAppNumArgs then
      try
        let (pf, exact) ← heqOfArgs ccache (heqFullAux cache ccache fuel) a b
        if exact || (fa.isConst && structuralHeads.contains fa.constName!) then
          r := (pf, exact)
      catch _ => pure ()
    cache.modify (·.insert (a, b) r)
    return r

/-- The levels and the four arguments of a goal `@HEq α a β b`. -/
def heqGoalArgs (g : MVarId) : MetaM (List Level × Array Expr) := do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``HEq 4 do throwError "the goal is not a heterogeneous equality"
  return (t.getAppFn.constLevels!, t.getAppArgs)

end DCAG.HEqCongr

open DCAG.HEqCongr in
/-- Close a goal `HEq a b` in which `a` and `b` are the same morphism up to proofs and up to the
spelling of the objects and categories they mention.  See `DCAG.HEqCongr.heqByCongr`. -/
elab (name := heqCongr) "heq_congr" : tactic => withMainContext do
  let g ← getMainGoal
  let (_, args) ← heqGoalArgs g
  g.assign (← heqByCongr args[1]! args[3]!)
  replaceMainGoal []

open DCAG.HEqCongr in
/-- Close a goal `HEq a b` in which `a` and `b` are the same term up to proofs and up to the
spelling of the objects, categories and instances they mention, by congruence through every
common head.  See `DCAG.HEqCongr.heqFullAux`. -/
elab (name := heqCongrFull) "heq_congr_full" : tactic => withMainContext do
  let g ← getMainGoal
  let (_, args) ← heqGoalArgs g
  let cache ← IO.mkRef {}
  let ccache ← IO.mkRef {}
  g.assign (← heqFullAux cache ccache 512 args[1]! args[3]!).1
  replaceMainGoal []

open DCAG.HEqCongr in
/-- Turn a goal `HEq (G.map (f ≫ g)) b` into `HEq (G.map f ≫ G.map g) b`, by
`CategoryTheory.Functor.map_comp` with the arguments read off the goal. -/
elab (name := heqSplitMapComp) "heq_split_map_comp" : tactic => withMainContext do
  let g ← getMainGoal
  let (lvl, args) ← heqGoalArgs g
  let lhs := args[1]!
  unless lhs.isAppOfArity `CategoryTheory.Functor.map 8 do
    throwError "heq_split_map_comp: the left-hand side is not the image of a morphism"
  let la := lhs.getAppArgs
  let k := la[7]!
  unless k.isAppOfArity `CategoryTheory.CategoryStruct.comp 7 do
    throwError "heq_split_map_comp: the left-hand side is not the image of a composite"
  let ka := k.getAppArgs
  let mapComp := mkAppN (mkConst `CategoryTheory.Functor.map_comp lhs.getAppFn.constLevels!)
    #[la[0]!, la[1]!, la[2]!, la[3]!, la[4]!, ka[2]!, ka[3]!, ka[4]!, ka[5]!, ka[6]!]
  let eqArgs := (← inferType mapComp).getAppArgs
  let lhsMC := eqArgs[1]!
  let rhs' := eqArgs[2]!
  let ty' ← inferType rhs'
  let g' ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``HEq lvl) ty' rhs' args[2]! args[3]!)
  let h1 := mkAppN (mkConst ``HEq.trans lvl) #[args[0]!, args[0]!, ty', lhs, lhsMC, rhs',
    ← heqByCongr lhs lhsMC, mkApp4 (mkConst ``heq_of_eq lvl) args[0]! lhsMC rhs' mapComp]
  g.assign (mkAppN (mkConst ``HEq.trans lvl)
    #[args[0]!, ty', args[2]!, lhs, rhs', args[3]!, h1, g'])
  replaceMainGoal [g'.mvarId!]

end
