/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforward
public import SchemeTheory.ToricSchemes.Variety.Defs

/-!
# Tori and toric varieties over an arbitrary field

## Main definitions

* `DCAG.Toric.fieldExtension`: the base change of schemes over $k$ to an extension of $k$.
* `DCAG.Toric.IsToric`: a scheme over $k$ is a toric variety for some split torus.
* `DCAG.Toric.IsTorus`: tori over $k$.
* `DCAG.Toric.IsArithmeticToric`: arithmetic toric varieties over $k$.
* `DCAG.Toric.IsArithmeticToricVariety`: arithmetic toric varieties with a given torus over
  $k$ which acts on them.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace DCAG.Toric

open scoped Obj

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]

/-- **Definition 5.16**.

Source statement: "For a scheme $Z$ over $k$, we call $Z \times_k \operatorname{Spec}(\overline{k})$
the base change of $Z$ to $\overline{k}$. Similarly, the base change to $\overline{k}$ of a morphism
$g\colon Z_1 \to Z_2$ over $k$ is the induced morphism from $Z_1 \times_k
\operatorname{Spec}(\overline{k})$ to $Z_2 \times_k \operatorname{Spec}(\overline{k})$ over
$\overline{k}$."

The base change of schemes over $k$ to an extension field $K$ of $k$. -/
@[paper Lan26n "5.16"]
noncomputable abbrev fieldExtension : Over (Spec (.of k)) ⥤ Over (Spec (.of K)) :=
  Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))

/-- A scheme over $k$ is a toric variety: it is one with some split torus. -/
def IsToric (Z : Over (Spec (.of k))) : Prop :=
  ∃ (T : Over (Spec (.of k))) (_ : GrpObj T) (_ : IsSplitTorus k T) (_ : ModObj T Z) (i : T ⟶ Z),
    IsToricVariety i

/-- A group scheme over $k$ is a torus if its base change to the algebraic closure $K$ of $k$ is a
split torus. -/
class IsTorus (T : Over (Spec (.of k))) [GrpObj T] : Prop where
  /-- The base change is a split torus. -/
  isSplitTorus : IsSplitTorus K ((fieldExtension K).obj T)

/-- A scheme over $k$ is an arithmetic toric variety if it is of finite presentation and its base
change to the algebraic closure $K$ of $k$ is a toric variety. -/
structure IsArithmeticToric (Z : Over (Spec (.of k))) : Prop where
  /-- The scheme is locally of finite presentation over $k$. -/
  locallyOfFinitePresentation : LocallyOfFinitePresentation Z.hom
  /-- The scheme is quasi-compact over $k$. -/
  quasiCompact : QuasiCompact Z.hom
  /-- The scheme is quasi-separated over $k$. -/
  quasiSeparated : QuasiSeparated Z.hom
  /-- The base change is a toric variety. -/
  isToric : IsToric ((fieldExtension K).obj Z)

/-- A scheme $Z$ of finite presentation over $k$ with an action of a torus $T$ over $k$ is an
arithmetic toric variety with torus $T$ if there is an open immersion of the base change of $T$ to
$K$ which makes the base change of $Z$ a toric variety for the base change of the action. -/
structure IsArithmeticToricVariety (T Z : Over (Spec (.of k))) [GrpObj T] [ModObj T Z] :
    Prop where
  /-- The scheme is locally of finite presentation over $k$. -/
  locallyOfFinitePresentation : LocallyOfFinitePresentation Z.hom
  /-- The scheme is quasi-compact over $k$. -/
  quasiCompact : QuasiCompact Z.hom
  /-- The scheme is quasi-separated over $k$. -/
  quasiSeparated : QuasiSeparated Z.hom
  /-- The base change is a toric variety for the base change of the action. -/
  exists_isToricVariety :
    ∃ i : (fieldExtension K).obj T ⟶ (fieldExtension K).obj Z, IsToricVariety i

end DCAG.Toric
