/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/Completion/Quasicoherent/HigherDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.CohomologyOfSheaves.CechAndResolutions.KInjectiveRestriction
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.MayerVietorisHgroup.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.ShortComplex.MapHomologyPi
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.IdealPowerMultiple
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.ReesGradedModule
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImageQcqs.Qcqs

/-!
# Higher direct images of `I ^ n F` are quasi-coherent

## Main results

* `DCAG.Algebraization.isQuasicoherent_higherDirectImage_idealPowerMultiple`: `R^p f_*(I ^ n F)` is
  quasi-coherent.

## References

* [Stacks Project, Tag 02O9](https://stacks.math.columbia.edu/tag/02O9)
* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Algebraization

/-- Let `f : X ⟶ Y` be quasi-compact and quasi-separated, `F` quasi-coherent on `X`, and `I` an
ideal sheaf on `Y`. Then `R^p f_*(I ^ n F)` is quasi-coherent. -/
instance isQuasicoherent_higherDirectImage_idealPowerMultiple {X Y : Scheme.{u}}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] (F : X.Modules) [F.IsQuasicoherent]
    (I : Y.IdealSheafData) (n : ℕ) (p : ℤ) :
    (((Scheme.Modules.pushforward f).rightDerivedPlus p).obj
      (idealPowerMultiple (I.comap f) n F).toSheafOfModules).IsQuasicoherent :=
  DCAG.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_higherDirectImage f
    (idealPowerMultiple (I.comap f) n F).toSheafOfModules p

end DCAG.Algebraization

end
