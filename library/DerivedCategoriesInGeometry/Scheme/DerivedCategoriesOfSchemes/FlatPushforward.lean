/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/Coherator/FlatPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherent.WeakSerre.DerivedComparison
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ModuleEmbedding.GabrielPopescu
public import Preliminaries.Injectives.DerivedCategory.ArbitraryModel
public import SchemeTheory.Schemes.QuasiCoherent.Coherator.FlatPullback

/-!
# The coherator as a right adjoint

The inclusion of the quasi-coherent modules on a scheme into all modules is exact and has the
coherator as a right adjoint.

## Main definitions

* `AlgebraicGeometry.quasicoherentModulesι`: the inclusion.
* `AlgebraicGeometry.coheratorAdjunction`: the adjunction.

## References

* [Stacks Project, Tag 077P](https://stacks.math.columbia.edu/tag/077P)
* [Stacks Project, Tag 08D8](https://stacks.math.columbia.edu/tag/08D8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe w w' u

/-! ### The inclusion of the quasi-coherent modules -/

/-- The inclusion of the quasi-coherent modules into the `𝒪_X`-modules. -/
public noncomputable def quasicoherentModulesι (X : Scheme.{u}) :
    Scheme.QuasicoherentModules X ⥤ X.Modules :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι

/-- The inclusion of the quasi-coherent modules is additive. -/
public instance quasicoherentModulesι_additive (X : Scheme.{u}) :
    (quasicoherentModulesι X).Additive :=
  inferInstanceAs ((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.Additive)

/-- The inclusion of the quasi-coherent modules is left exact. -/
public instance quasicoherentModulesι_preservesFiniteLimits (X : Scheme.{u}) :
    PreservesFiniteLimits (quasicoherentModulesι X) :=
  inferInstanceAs (PreservesFiniteLimits (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι)

/-- The inclusion of the quasi-coherent modules is right exact. -/
public instance quasicoherentModulesι_preservesFiniteColimits (X : Scheme.{u}) :
    PreservesFiniteColimits (quasicoherentModulesι X) :=
  inferInstanceAs (PreservesFiniteColimits (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι)

/-- The inclusion of the quasi-coherent modules is left adjoint to the coherator
([Stacks, Tag 077P]). -/
public noncomputable def coheratorAdjunction (X : Scheme.{u}) :
    quasicoherentModulesι X ⊣ coherator X :=
  have := quasicoherentInclusion_isLeftAdjoint X
  Adjunction.ofIsLeftAdjoint (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι

end AlgebraicGeometry

end
