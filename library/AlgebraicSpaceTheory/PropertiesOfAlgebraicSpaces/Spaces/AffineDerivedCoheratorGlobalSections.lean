/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineDerivedCoheratorGlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineCoheratorGlobalSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import Preliminaries.DerivedCategories.DerivedCategory.PostcomposedTotalRightDerived
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall

/-!
# The derived coherator of an affine algebraic space is the associated complex of `RΓ`

Let `X` be an affine algebraic space over a scheme `S` contained in a big fppf site `B` and set
`A = Γ(X, 𝒪_X)`. The derived coherator `RQ_X : D(𝒪_X) ⥤ D(QCoh(𝒪_X))` sends an object `E` to
the complex of quasi-coherent `𝒪_X`-modules associated to the object `RΓ(X, E)` of `D(A)`.

## Main definitions

* `AlgebraicGeometry.Space.modulesAbelianSmallEtale`,
  `AlgebraicGeometry.Space.quasicoherentSheavesAbelianSmallEtale`,
  `AlgebraicGeometry.Space.modulesHasDerivedCategorySmallEtale` and
  `AlgebraicGeometry.Space.quasicoherentSheavesHasDerivedCategorySmallEtale`: the abelian
  structures on `Mod(𝒪_X)` and `QCoh(𝒪_X)` at the universe of the schemes, and the models of
  their unbounded derived categories.
* `AlgebraicGeometry.Space.derivedCoheratorSmallEtale` is `RQ_X`, the total right derived
  functor of a coherator `Q_X`.

## References

* [Stacks Project, Tag 08H0](https://stacks.math.columbia.edu/tag/08H0)
* [Stacks Project, Tag 08D9](https://stacks.math.columbia.edu/tag/08D9)
* [Stacks Project, Tag 077V](https://stacks.math.columbia.edu/tag/077V)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
attribute [local instance] ModuleCat.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.SiteModules

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-! ### The abelian structures and the derived-category models at the universe of the schemes -/

/-- The `𝒪_X`-modules on the small étale ringed site of an algebraic space are abelian at the
universe of the schemes. -/
abbrev modulesAbelianSmallEtale : Abelian (Modules.{u, u} B S hS F hF) :=
  SheafOfModules.instAbelian _

end AlgebraicGeometry.Space

end
