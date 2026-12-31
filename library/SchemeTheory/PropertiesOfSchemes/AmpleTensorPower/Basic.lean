/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleTensorPower/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.Stalk
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Multiplication
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.TensorPower
public import SchemeTheory.PropertiesOfSchemes.AffineNonvanishing.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import Preliminaries.SheavesOnSpaces.Glueing.Sheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import SchemeTheory.Divisors.Norm.Basic
public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization

/-!
# Powers of an invertible module on a scheme

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.tensorPowerModules`: the powers of an invertible module on a
  scheme `X`, as objects of `X.Modules`.

## Main results

* `DCAG.SheafOfModules.nonvanishingOpen_sectionsMap`: an isomorphism of invertible modules preserves
  the nonvanishing opens of global sections.

## References

* [EGA II, Proposition 4.5.6(i)]
* [Stacks Project, Tag 01PT](https://stacks.math.columbia.edu/tag/01PT)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

variable {X : RingedSpace.{u, u}} [∀ x : X.carrier, IsLocalRing
  (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X x)]

/-- An isomorphism of invertible modules preserves the nonvanishing opens of global sections. -/
theorem nonvanishingOpen_sectionsMap
    {L M : _root_.SheafOfModules.{u} (structureSheafRing X)}
    [IsInvertible X.presheaf (structureSheafRing X).property L]
    [IsInvertible X.presheaf (structureSheafRing X).property M]
    (e : L ≅ M) (s : L.sections) :
    nonvanishingOpen M (_root_.SheafOfModules.sectionsMap e.hom s) = nonvanishingOpen L s :=
  Opens.ext (nonvanishingLocus_sectionsMap X e s)


end DCAG.SheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

open DCAG.SheafOfModules DCAG.SheafOfModules.Invertible

/-- The `n`-th power of an invertible module on a scheme `X`, as an object of `X.Modules`. -/
noncomputable abbrev tensorPowerModules {X : Scheme.{u}} (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L] (n : ℤ) : X.Modules :=
  DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L n


end AlgebraicGeometry.Scheme.Modules
