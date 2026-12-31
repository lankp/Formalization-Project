/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModuleStalkTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleStalkConservative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSitePoint
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkTensorMixed
public import Preliminaries.ModulesOnSites.Tensor

/-!
# The geometric stalk of a tensor product of modules

## Main definitions

* `AlgebraicGeometry.Space.geometricModuleStalkTensorIso`: the isomorphism $(M \otimes N)_{\bar x}
  \cong M_{\bar x} \otimes N_{\bar x}$ at a geometric point $\bar x$ of an algebraic space.

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 04G0](https://stacks.math.columbia.edu/tag/04G0)
* [Stacks Project, Tag 04K0](https://stacks.math.columbia.edu/tag/04K0)
* [Stacks Project, Tag 0DK4](https://stacks.math.columbia.edu/tag/0DK4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.SheafOfModules

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
    (𝒜 : Sheaf (SmallEtale.topology B S hS X) CommRingCat.{u})

/-- For modules $M$ and $N$ over a sheaf of rings $\mathcal A$ on the small étale site and a
geometric point $\bar x$, the isomorphism $(M \otimes N)_{\bar x} \cong M_{\bar x} \otimes N_{\bar
x}$ over $\mathcal A_{\bar x}$. -/
noncomputable def geometricModuleStalkTensorIso (x : GeometricPoint B S hS X)
    (M N : SheafOfModules.{u, u, u + 1, u}
      (DCAG.commRingSheafToRingSheaf.{u, u + 1, u} 𝒜)) :
    (DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS X x hX) 𝒜).obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u} 𝒜).obj M).obj N) ≅
      ((curriedTensor (ModuleCat.{u}
            (DCAG.ringFiber (etaleSitePoint B S hS X x hX) 𝒜.obj))).obj
          ((DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS X x hX) 𝒜).obj M)).obj
        ((DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS X x hX) 𝒜).obj N) :=
  DCAG.tensorSheafModuleFiberIso (etaleSitePoint B S hS X x hX) 𝒜 M N

end AlgebraicGeometry.Space
