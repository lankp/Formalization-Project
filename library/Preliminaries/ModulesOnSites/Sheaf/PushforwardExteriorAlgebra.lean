/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardExteriorAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.ExteriorAlgebraPullback
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AlgebraBundleStalk
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.RingTheory.PicardGroup
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import Preliminaries.ModulesOnSites.Sheaf.TensorExteriorSymmetricAlgebras
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.Det
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.Invertible
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.Localization
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.RankStrata
public import Preliminaries.SheavesOfModules.Invertible
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.SubmoduleFactorThru
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import Preliminaries.ModulesOnSites.Sheaf.SliceExteriorAlgebra
import Preliminaries.Tags.StacksAttribute

/-!
# Comparing an exterior algebra with the source site's own, along a pushforward of sites

Let `G : Cs ⥤ Ct` be a continuous and cocontinuous functor of sites, `O♯` a sheaf of commutative
rings on the target site, `M` a sheaf of modules over the underlying sheaf of rings, and `A` a
sheaf of graded algebras with a square-zero degree-one generator `gen : M ⟶ A.piece 1`. This
file provides the material for comparing the pushforward `G_*A` with a graded algebra of `G_*M`
on the source site, in a form that carries the **algebra structure** and not only a degreewise
isomorphism of sheaves of modules.

`DCAG.SheafOfModules.exteriorPowerPushforwardIso`
(`Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras`) already compares
`G_*(⋀ⁿ M)` with `⋀ⁿ(G_*M)` for an arbitrary pair of exterior algebras, but it is assembled
from the two universal properties and carries no compatibility with the multiplication
`A.exterior.mul 1 n` or with the generator `A.exteriorGenerator`, which is what
`SheafOfModules.TensorExteriorSymmetricAlgebras.IsExteriorAnnihilated` is phrased in. This file
is the pushforward twin of
`Preliminaries.ModulesOnSites.Sheaf.SliceExteriorAlgebra`, which does the same for the
restriction to a slice site: the comparison is made through the model both sides are
sheafifications of, the degreewise sheafification of the sectionwise exterior power, where it is
componentwise the identity, so the generator and the multiplication match on the nose.

## Main definitions

* `SheafOfModules.GradedAlgebra.pushforwardAlg`: the pushforward `G_*A` of a sheaf of graded
  algebras along a continuous functor of sites, with no change of scalars. It is
  `SheafOfModules.GradedAlgebra.pushforward` at the identity change of scalars, so that the
  pushed-forward sheaf of rings is the target rather than an argument.

## Main results

* `SheafOfModules.TensorExteriorSymmetricAlgebras`
  `.isExteriorAnnihilated_of_pushforwardComparison`: **a generator- and multiplication-compatible
  comparison across `G` carries exterior annihilated sections to exterior annihilated
  sections.**

## Implementation notes

**Why the restriction to a slice site and the pushforward are two developments and not one.**
`DCAG.SheafOfModules.SliceSheafification.sheafifyOverIso`,
`PresheafOfModules.extPowOverIso` and `DCAG.SheafOfModules.sectionwiseExteriorPowerOverIso`
are the cases `G := Over.forget U` of
`DCAG.SheafOfModules.PushforwardSheafification.pushforwardSheafifyIso`,
`PresheafOfModules.extPowPushforwardIso` and
`DCAG.SheafOfModules.sectionwiseExteriorPowerPushforwardIso`, and
`SheafOfModules.GradedAlgebra.over` is the case `G := Over.forget U` of
`GradedAlgebra.pushforwardAlg` here. Correspondingly every statement of
`Preliminaries.ModulesOnSites.Sheaf.SliceExteriorAlgebra` is the case
`G := Over.forget U` of a statement here, with the same proof. Restating the slice file as
corollaries of this one would remove the duplication; it is not done here because
the slice statements are consumed and because the two spellings of the restricted sheaf of
rings, `R.over U` against `pushforwardRingSheaf (J.over U) (Over.forget U) R`, have to be
reconciled first.

**The same three expensive definitional unfoldings, in the same places.** The implementation
notes of the slice file apply verbatim.

1. The defeq `PresheafOfModules.sitePushforward G = presheafPushforwardFunctor` is `rfl` and
   cheap at an arbitrary presheaf of modules (`sitePushforward_eq_presheafPushforwardFunctor`),
   but at a **concrete** `PresheafOfModules.extPow` it is a query on the two module structures on
   `⋀ⁿ` and it exceeds the heartbeat budget. It is affordable inside the `≪≫` of
   `DCAG.SheafOfModules.sectionwiseExteriorPowerPushforwardIso`, where the two sides are
   sheafifications, and it is **not** affordable as the type of an argument: passing
   `Hom.app (extPowPushforwardIso G n M.val).inv V z` to
   `pushforwardSheafifyHom_sheafifyUnit` times out at `isDefEq`.
   `pushforwardRestrictIso` discharges the query once, abstractly, exactly as
   `SheafOfModules.sliceRestrictIso` does for the slice site, and
   `extPowPushforwardPresheafIso` is the leg every concrete use goes through.
2. `rw` cannot cross the two defeq-but-distinct spellings of the pushed-forward sheaf of rings,
   `pushforwardRingSheaf Js G (toRingCat Jt O♯)` and
   `toRingCat Js (DCAG.SheafOfModules.pushforwardCommRingSheaf Js G)`: the slice file's `rw`
   chain in `isExteriorAnnihilated_of_comparison` fails here with a target that is not
   type-correct at `implicit` transparency. The repair is the one the slice file documents for
   its own crossing — the chain is written in term mode, as `Eq.trans` of `congrArg`s, which is
   defeq-tolerant.
3. Every implicit argument is named at each application. In particular the sheaf of commutative
   rings of `TensorExteriorSymmetricAlgebras` must be supplied: with `G_*F` as the module
   argument, inferring it is the higher-order problem
   `toRingCat Js ?O♯ =?= pushforwardRingSheaf Js G (toRingCat Jt O♯)`, which does not resolve.
   This is the discipline recorded in
   `Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras`.

**What a cross-site `determinantIsoOfComparison` would need, and why this file stops at a
morphism.** `SheafOfModules.TensorExteriorSymmetricAlgebras.determinantIsoOfComparison` compares
the determinants of two bundles **on one site**, and three separate things obstruct a version
across `G`, of which `exteriorAnnihilatorPushforwardHom` resolves only the first half of the
first.

* `IsExteriorAnnihilated` quantifies over *every* arrow out of the object. An arrow `V ⟶ W` of
  the source site gives an arrow `G V ⟶ G W`, so the condition over `G V` implies the condition
  over `V` and the morphism of this file exists for an arbitrary continuous `G`. The converse
  reads the condition over `G V` off the arrows in the image of `G` alone, and that needs `G` to
  be essentially surjective.
* `exteriorAnnihilatorIso` is built with `SheafOfModules.Submodule.factorThru` in both
  directions, and in the backwards direction the source has to be presented as a submodule of
  `G_*(⋀ⁿ F)`. The pushforward of a `SheafOfModules.Submodule` is a submodule of the pushforward
  sectionwise, but its `isSheaf` field asks that membership over `G V` follow from membership on
  a `Js`-covering sieve of `V`, which is cover-preservation of `G` — not a consequence of
  continuity.
* `determinant` is a **coproduct** over the degrees, and `sheafPushforwardFunctor` is a right
  adjoint, which need not preserve coproducts. So even with the annihilators identified
  degreewise there is no comparison of `G_*det(F)` with `det(G_*F)`.

All three hold when `G` is an equivalence of sites, which is the case
`TopologicalSpace.Opens.overEquivalence` that Tag 0FJN needs; none of them is available in the
generality of this file's hypotheses, and no weakening of `IsExteriorAnnihilated` would make a
general-`G` statement true. A second route for Tag 0FJN avoids the question entirely: at
constant rank `r` the determinant *is* the top exterior power
(`SheafOfModules.TensorExteriorSymmetricAlgebras.determinantIsoExteriorPower`), and that is
carried across `G` by `SheafOfModules.exteriorPushforwardIso` alone.

**No compiler option is set and no heartbeat limit is raised.** Every defeq here is at the
default budget.

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 0FJN](https://stacks.math.columbia.edu/tag/0FJN)
* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf Opposite PresheafOfModules
  DCAG.SheafOfModules.PushforwardSheafification

universe w t a v u v' u'

namespace SheafOfModules

section GradedPushforward

variable {Cs : Type u} [Category.{v} Cs] {Ct : Type u'} [Category.{v'} Ct]
  (Js : GrothendieckTopology Cs) {Jt : GrothendieckTopology Ct} (G : Cs ⥤ Ct)
  [G.IsContinuous Js Jt] {R : Sheaf Jt RingCat.{t}}

/-- The pushforward `G_*A` of a sheaf of graded algebras along a continuous functor of sites,
with no change of scalars: its homogeneous pieces are the pushforwards of those of `A`, and its
multiplication and unit are those of `A` read on the objects `G V`.

This is `SheafOfModules.GradedAlgebra.pushforward` at the identity homomorphism of
`pushforwardRingSheaf Js G R`, which is the change of scalars that changes nothing; the two
are equal by `rfl`. The abbreviation exists because the pushforward of a sheaf of rings is
then the *target* of the construction rather than an argument of it, which is the shape the
exterior-algebra comparison below is stated at. -/
noncomputable def GradedAlgebra.pushforwardAlg (A : GradedAlgebra.{t, a} R) :
    GradedAlgebra.{t, a} (pushforwardRingSheaf Js G R) :=
  GradedAlgebra.pushforward.{t, a} (𝟙 (pushforwardRingSheaf Js G R)) A

@[simp]
theorem GradedAlgebra.pushforwardAlg_piece (A : GradedAlgebra.{t, a} R) (n : ℤ) :
    (GradedAlgebra.pushforwardAlg.{t, a} Js G A).piece n =
      (sheafPushforwardFunctor.{a} Js G R).obj (A.piece n) := rfl

@[simp]
theorem GradedAlgebra.pushforwardAlg_mul_app (A : GradedAlgebra.{t, a} R) (i j : ℤ)
    (V : Csᵒᵖ) : ((GradedAlgebra.pushforwardAlg.{t, a} Js G A).mul i j).app V =
      (A.mul i j).app (G.op.obj V) := rfl

@[simp]
theorem GradedAlgebra.pushforwardAlg_one_eval (A : GradedAlgebra.{t, a} R) (V : Csᵒᵖ) :
    (GradedAlgebra.pushforwardAlg.{t, a} Js G A).one.eval V = A.one.eval (G.op.obj V) := rfl

end GradedPushforward

end SheafOfModules

end
