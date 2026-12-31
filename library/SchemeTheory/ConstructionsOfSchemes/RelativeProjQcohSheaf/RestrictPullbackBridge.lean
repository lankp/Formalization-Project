/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/RestrictPullbackBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.LaurentAlgebraCongr

/-!
# The restriction of an inverse image along an open immersion

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.restrictPullbackFunctorCompIso`: for `f : T ⟶ S`, an
  open immersion `a : V ⟶ T` and an `𝒪_S`-module `N`, the isomorphism of the restriction of `f^*N`
  along `a` with `(a ≫ f)^*N`.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory

open AlgebraicGeometry DCAG.RingedSpace

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

/-- The restriction along an open immersion `a` of the inverse image of a module along `f` is its
inverse image along `a ≫ f`. -/
def restrictPullbackFunctorCompIso {V T S : Scheme.{u}} (f : T ⟶ S) (a : V ⟶ T)
    [IsOpenImmersion a] (N : SheafOfModules.{u} (structureRingSheaf S.toRingedSpace)) :
    Scheme.Modules.restrict ((pullbackFunctor (ringedSpaceHom f)).obj N) a ≅
      (pullbackFunctor (ringedSpaceHom (a ≫ f))).obj N :=
  (Scheme.Modules.restrictFunctorIsoPullback a).app _ ≪≫ (Scheme.Modules.pullbackComp a f).app N

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
