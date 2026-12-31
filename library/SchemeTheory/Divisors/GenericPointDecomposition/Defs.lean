/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GenericPointDecomposition/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Stalk
public import SchemeTheory.Divisors.Meromorphic.MeromorphicSections

/-!
# Meromorphic functions and generic points: definitions

## Main definitions

* `DCAG.AlgebraicGeometry.GenericPointDecomposition.totalQuotientRingCatSheaf`,
  `toTotalQuotientRingCatSheaf`: the sheaf of meromorphic functions as a sheaf of rings, and the
  map to it.
* `DCAG.AlgebraicGeometry.GenericPointDecomposition.genericPointStalkModule`: the pushforward to
  `X` of the structure sheaf of the spectrum of the local ring at a point.
* `DCAG.AlgebraicGeometry.GenericPointDecomposition.genericPointStalkModuleOf`: the same for an
  `𝒪_X`-module.
* `DCAG.AlgebraicGeometry.GenericPointDecomposition.meromorphicSections`: the sheaf of meromorphic
  sections of a module, as an `𝒪_X`-module.

## References

* [Stacks Project, Tag 0EMF](https://stacks.math.columbia.edu/tag/0EMF)
* [Stacks Project, Tag 02OW](https://stacks.math.columbia.edu/tag/02OW)
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.GenericPointDecomposition

variable (X : Scheme.{u})

/-- The sheaf of total quotient rings of a scheme, as a sheaf with values in `RingCat`. -/
noncomputable abbrev totalQuotientRingCatSheaf : TopCat.Sheaf RingCat.{u} X :=
  (sheafCompose (Opens.grothendieckTopology X)
    (forget₂ CommRingCat RingCat.{u})).obj X.totalQuotientSheaf

/-- The canonical morphism from the structure sheaf of a scheme to its sheaf of total quotient
rings, regarded as a morphism of `RingCat`-valued sheaves of rings. -/
noncomputable abbrev toTotalQuotientRingCatSheaf :
    X.ringCatSheaf ⟶ totalQuotientRingCatSheaf X :=
  (sheafCompose (Opens.grothendieckTopology X)
    (forget₂ CommRingCat RingCat.{u})).map X.toTotalQuotientSheaf

/-- The contribution of a generic point `η` to the sheaf of meromorphic functions: the structure
sheaf of the spectrum of the local ring `𝒪_{X, η}`, pushed forward to `X` along the canonical
morphism `Spec 𝒪_{X, η} ⟶ X`. -/
noncomputable abbrev genericPointStalkModule (η : genericPoints X) : X.Modules :=
  (Scheme.Modules.pushforward (X.fromSpecStalk η.1)).obj
    (SheafOfModules.unit (Spec (X.presheaf.stalk η.1)).ringCatSheaf)

/-- The contribution `j_{η,*} F_η` of a generic point `η` to the sheaf of meromorphic sections of
`F`: the pushforward to `X` of the pullback of `F` to the spectrum of the local ring at `η`. -/
noncomputable abbrev genericPointStalkModuleOf (F : X.Modules) (η : genericPoints X) :
    X.Modules :=
  (Scheme.Modules.pushforward (X.fromSpecStalk η.1)).obj
    ((Scheme.Modules.pullback (X.fromSpecStalk η.1)).obj F)

/-- The sheaf of meromorphic sections of an `𝒪_X`-module `F`, as an `𝒪_X`-module. -/
noncomputable abbrev meromorphicSections (F : X.Modules) : X.Modules :=
  (SheafOfModules.restrictScalars (toTotalQuotientRingCatSheaf X)).obj
    (meromorphicSectionSheaf X.sheaf F)

end DCAG.AlgebraicGeometry.GenericPointDecomposition
