/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DeRham/Gysin/GysinChartRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.DeRham.Complex.BaseChange
public import Preliminaries.SheavesOfModules.ClosedPushforward.Basic
public import SchemeTheory.MorphismsOfSchemes.ConormalSequenceRight.Basic
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Homology.Augment
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingAugmentation
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import Preliminaries.Injectives.GabrielPopescu
public import Preliminaries.CohomologyOfSheaves.Sheaves.Functors.Module.FlatPullback
public import Preliminaries.SheavesOfModules.Bridge.EssentialImage
public import Preliminaries.SheavesOfModules.SupportedSectionsSheaf
public import Preliminaries.DerivedCategories.DerivedFunctorLongExact
public import SchemeTheory.Schemes.RelativeMayerVietoris.Restriction
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Preliminaries.Categories.Localization.AbsoluteLeftDerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.RestrictionCoverTriangle
public import Preliminaries.DerivedCategories.Absolute
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution

/-!
# Restriction of relative differential forms to an open subscheme

For a morphism `π : X ⟶ S` and an open `W` of `X`, the restriction of `Ω^n_{X/S}` to `W` is
`Ω^n_{W/S}`, in every degree `n`. This is the analogue in degree `n` of
`DCAG.AlgebraicGeometry.DifferentialsRestrict.restrictIso`.

## Main definitions

* `DCAG.AlgebraicGeometry.DifferentialsRestrict.restrictFormsIso`: for a commutative square whose
  horizontal arrows are an open immersion `f : X' ⟶ X` and an étale `g : S' ⟶ S`, the identification
  `(Ω^n_{X/S})|_{X'} ≅ Ω^n_{X'/S'}` in every degree.
* `DCAG.AlgebraicGeometry.DifferentialsRestrict.relativeDifferentialFormsRestrictIso`: the special
  case `(Ω^n_{X/S})|_W ≅ Ω^n_{W/S}` of an open subscheme over the same base, and
  `relativeDifferentialFormsRestrictIsoOfEq`, the same with the structural morphism of `W` presented
  as an arbitrary morphism equal to `W.ι ≫ π`.

## Implementation notes

Restriction along an open immersion is the inverse image
(`AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback`), and on inverse images the canonical
map `AlgebraicGeometry.Scheme.Hom.relativeDifferentialFormsMap` of a square with étale horizontal
arrows is an isomorphism in every degree.

## References

* [Stacks Project, Tag 0FLV](https://stacks.math.columbia.edu/tag/0FLV)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace DCAG.AlgebraicGeometry.DifferentialsRestrict

open AlgebraicGeometry.Scheme.Hom

variable {X' X S' S : Scheme.{u}}

/-- The comparison `(Ω^n_{X/S})|_{X'} ⟶ Ω^n_{X'/S'}` attached to a commutative square whose
left-hand arrow `f : X' ⟶ X` is an open immersion: restriction along `f` is the inverse image
along `f`, and on inverse images this is the canonical map
`AlgebraicGeometry.Scheme.Hom.relativeDifferentialFormsMap` of the square. -/
def toRestrictForms (f : X' ⟶ X) [IsOpenImmersion f] (p : X ⟶ S) (p' : X' ⟶ S') (g : S' ⟶ S)
    (hcomm : f ≫ p = p' ≫ g) (n : ℤ) :
    Scheme.Modules.restrict (relativeDifferentialForms p n) f ⟶
      relativeDifferentialForms p' n :=
  (Scheme.Modules.restrictFunctorIsoPullback f).hom.app (relativeDifferentialForms p n) ≫
    relativeDifferentialFormsMap f p p' g hcomm n

/-- **Stacks Project, Tag 0FLV.** If the two horizontal arrows of the square are étale — and an
open immersion is étale — then `toRestrictForms` is an isomorphism in every degree. -/
theorem isIso_toRestrictForms (f : X' ⟶ X) [IsOpenImmersion f] (p : X ⟶ S) (p' : X' ⟶ S')
    (g : S' ⟶ S) [Etale g] (hcomm : f ≫ p = p' ≫ g) (n : ℤ) :
    IsIso (toRestrictForms f p p' g hcomm n) := by
  have hmap : IsIso (relativeDifferentialFormsMap f p p' g hcomm n) :=
    isIso_relativeDifferentialFormsMap_of_etale f p p' g hcomm n
  rw [toRestrictForms]
  infer_instance

/-- **Stacks Project, Tag 0FLV: the restriction of the relative differential `n`-forms along an
open immersion is the relative differential `n`-forms of the restricted morphism**, in every
degree `n`. This is the degree-`n` analogue of
`DCAG.AlgebraicGeometry.DifferentialsRestrict.restrictIso`, which is the case of the module of
relative differentials itself. -/
def restrictFormsIso (f : X' ⟶ X) [IsOpenImmersion f] (p : X ⟶ S) (p' : X' ⟶ S') (g : S' ⟶ S)
    [Etale g] (hcomm : f ≫ p = p' ≫ g) (n : ℤ) :
    Scheme.Modules.restrict (relativeDifferentialForms p n) f ≅
      relativeDifferentialForms p' n :=
  letI := isIso_toRestrictForms f p p' g hcomm n
  asIso (toRestrictForms f p p' g hcomm n)

/-- The forward map of `restrictFormsIso` is `toRestrictForms`. -/
@[simp]
theorem restrictFormsIso_hom (f : X' ⟶ X) [IsOpenImmersion f] (p : X ⟶ S) (p' : X' ⟶ S')
    (g : S' ⟶ S) [Etale g] (hcomm : f ≫ p = p' ≫ g) (n : ℤ) :
    (restrictFormsIso f p p' g hcomm n).hom = toRestrictForms f p p' g hcomm n :=
  rfl

variable (π : X ⟶ S) (W : X.Opens)

/-- **`(Ω^n_{X/S})|_W ≅ Ω^n_{W/S}` for an open subscheme `W` of `X`**, with the structural
morphism of `W` presented as an arbitrary morphism `π'` equal to `W.ι ≫ π`. The square has
`𝟙 S` on the base, which is étale. -/
def relativeDifferentialFormsRestrictIsoOfEq {π' : W.toScheme ⟶ S} (hπ' : W.ι ≫ π = π')
    (n : ℤ) :
    Scheme.Modules.restrict (relativeDifferentialForms π n) W.ι ≅
      relativeDifferentialForms π' n :=
  restrictFormsIso W.ι π π' (𝟙 S) (by rw [hπ', Category.comp_id]) n

/-- **`(Ω^n_{X/S})|_W ≅ Ω^n_{W/S}` for an open subscheme `W` of `X`**, in every degree `n`. -/
def relativeDifferentialFormsRestrictIso (n : ℤ) :
    Scheme.Modules.restrict (relativeDifferentialForms π n) W.ι ≅
      relativeDifferentialForms (W.ι ≫ π) n :=
  relativeDifferentialFormsRestrictIsoOfEq π W rfl n

end DCAG.AlgebraicGeometry.DifferentialsRestrict

end
