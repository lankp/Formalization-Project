/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/HigherDirectImage/LocalizationIsomorphisms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives

/-!
# Localization of higher direct images

Let `f : X ⟶ Y` be a morphism of ringed spaces, `V ⊆ Y` open and `U = f⁻¹(V)`. Higher direct
images commute with restriction to `V`: `(R^p f_* ℱ)|_V ≅ R^p (f|_U)_* (ℱ|_U)`. The restriction of
an injective sheaf of modules to an open subspace is injective.

## Main results

* `restMod_preservesInjective`: restriction to an open subspace preserves injective sheaves of
  modules.
* `higherDirectImageRestrictIso`: higher direct images commute with restriction to an open
  subspace.

## References

* [The Stacks Project, Tag 01E1](https://stacks.math.columbia.edu/tag/01E1)
* [The Stacks Project, Tag 01E5](https://stacks.math.columbia.edu/tag/01E5)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.Cohomology.HigherDirectImage

/-! ### Restriction to an open subspace preserves injective modules -/

section Injectives

/-- **Stacks 01E1.** The restriction of an injective sheaf of modules to an open subspace is
injective. -/
@[stacks 01E1 "restriction_preserves_injectives"]
public theorem restMod_preservesInjective (X : SheafedSpace.{u + 1, u, u} RingCat.{u})
    (U : Opens X.carrier) (I : SheafOfModules.{u} (OXSh X)) [Injective I] :
    Injective ((restMod X U).obj I) :=
  (ExtensionByZeroModules.preservesInjectiveObjects_jStar U (OXSh X)).injective_obj ‹_›

variable (X : RingedSpace.{u, u}) (U : Opens X)

/-- Restriction of sheaves of modules to an open subspace of a ringed space preserves injective
objects. -/
instance moduleRestriction_preservesInjectiveObjects :
    (moduleRestriction X U).PreservesInjectiveObjects :=
  ExtensionByZeroModules.preservesInjectiveObjects_jStar U (structureSheafRing X)

/-- Restriction to an open subspace preserves finite colimits. -/
instance moduleRestriction_preservesFiniteColimits :
    PreservesFiniteColimits (moduleRestriction X U) :=
  have := moduleRestriction_isLeftAdjoint X U
  inferInstance

end Injectives

/-! ### Higher direct images -/

section HigherDirectImage

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) (V : Opens Y)

/-- The localization isomorphism obtained from the injectivity of restrictions of injective
modules. -/
noncomputable def higherDirectImageRestrictIsoSucc (p : ℕ) :
    moduleRestriction X (preimageOpen f V) ⋙
          (modulePushforward (restrictedMorphism f V)).rightDerived p ≅
        (modulePushforward f).rightDerived p ⋙ moduleRestriction Y V :=
  (rightDerivedPushforwardRestrictIso f V p ≪≫
    DCAG.Cohomology.CompositeRightDerived.compRightDerivedNatIso (moduleRestriction X
      (preimageOpen f V))
      (modulePushforward (restrictedMorphism f V)) p).symm

/-- The localization isomorphism in degree zero, given by `modulePushforwardRestrictIso` and the
identification of a left exact functor with its zeroth right derived functor. -/
noncomputable def higherDirectImageRestrictIsoZero :
    moduleRestriction X (preimageOpen f V) ⋙
          (modulePushforward (restrictedMorphism f V)).rightDerived 0 ≅
        (modulePushforward f).rightDerived 0 ⋙ moduleRestriction Y V :=
  Functor.isoWhiskerLeft (moduleRestriction X (preimageOpen f V))
      (modulePushforward (restrictedMorphism f V)).rightDerivedZeroIsoSelf ≪≫
    modulePushforwardRestrictIso f V ≪≫
    Functor.isoWhiskerRight (modulePushforward f).rightDerivedZeroIsoSelf.symm
      (moduleRestriction Y V)

/-- **Stacks 01E5.** Higher direct images commute with restriction to an open subspace: for
`U = f⁻¹(V)`, `R^p (f|_U)_* (ℱ|_U) ≅ (R^p f_* ℱ)|_V`, naturally in `ℱ`. In degree zero it is the
comparison before deriving. -/
@[stacks 01E5 "higher direct images", sga "4 V 5.1" "Clause 3, special case"]
noncomputable def higherDirectImageRestrictIso (p : ℕ) :
    moduleRestriction X (preimageOpen f V) ⋙
          (modulePushforward (restrictedMorphism f V)).rightDerived p ≅
        (modulePushforward f).rightDerived p ⋙ moduleRestriction Y V :=
  match p with
  | 0 => higherDirectImageRestrictIsoZero f V
  | n + 1 => higherDirectImageRestrictIsoSucc f V (n + 1)

end HigherDirectImage

end DCAG.Cohomology.HigherDirectImage

end
