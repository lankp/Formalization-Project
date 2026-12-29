/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleNonvanishing/TwistHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AmpleNonvanishing.TermwiseTwist
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.CohomologyOnSites.DerivedTensor.FlatnessAndRightExactness

/-!
# The cohomology sheaves of the twist by an invertible module, and the class of a section

`DCAG.AmpleNonvanishing.termwiseTwist X L K` is the complex `p ↦ K^p ⊗_{𝒪_X} L`, which
`DCAG.AmpleNonvanishing.derivedTensorSingleInvertibleTermwiseIso` identifies with
`K ⊗^𝐋_{𝒪_X} L[0]` when `L` is invertible. This file computes its cycles and its cohomology
sheaves,

`Z^p(K ⊗ L) ≅ Z^p(K) ⊗ L` and `H^p(K ⊗ L) ≅ H^p(K) ⊗ L`,

and shows that the two comparisons agree with the projection of cycles onto cohomology, so that
a **section** of the twisted cycles has, as its class, the twist of the class of the
corresponding section of the cycles.

This is the input [Stacks, Tag 0BQR] needs in order to see that the global cocycle its proof
builds is a **nonzero** class — the part that says the twist does not disturb the cohomology
sheaves, and does not disturb the class of a section either. The remaining ingredient of that
step, the trivialization of `L ^⊗ n` by a nonvanishing section over `X_s`, is clause 2 of
[Stacks, Tag 01CY] and is already available on sections as
`DCAG.SectionProduct.eq_zero_of_tensorSection_eq_zero`.

## Why it is five short declarations

Tensoring on the right with a fixed module is `(sheafTensor 𝒪_X).flip.obj L`, and
`DCAG.AmpleNonvanishing.termwiseTwist` is *definitionally* that functor applied degreewise:
`CochainComplex.KFlatBifunctor.rowComplex` has `X p = (F.obj (K.X p)).obj L` and
`d = (F.map (K.d p p')).app L`, which is exactly what `Functor.mapHomologicalComplex` gives for
`F.flip.obj L`. So the content is entirely in the hypotheses of
`DCAG.DerivedCategoryHomology.mapHomologicalComplexHomologyIso` and of
`DCAG.DerivedCategoryHomology.mapHomologicalComplexCyclesIso`, namely that
`(sheafTensor 𝒪_X).flip.obj L` is additive and exact:

* additivity is the additivity of the bifunctor together with `NatTrans.app_add`;
* exactness is `DCAG.SheafOfModules.exactFunctor_sheafTensorFlip_of_isFlat` —
  `AlgebraicGeometry.SheafOfModules.IsFlat` *is* exactness of that very functor, so the lemma is
  the identity — fed with `DCAG.AmpleNonvanishing.isFlat_of_isInvertibleModule`.

The spelling of the structure sheaf is `X.toRingedSpace.sheaf` throughout, which is the one the
`Additive` and `HasMapBifunctor` instances of the tensor bifunctor are seated at; see the
implementation notes of
`library/SchemeTheory/CohomologyOfSchemes/AmpleNonvanishing/InvertibleTwistDerived.lean`.

## Where the section statement comes from

The comparison `(S.map F).cycles ≅ F.obj S.cycles` for a functor preserving left homology is
Mathlib's `CategoryTheory.ShortComplex.mapCyclesIso`, whose compatibility with the *inclusion*
of cycles is `CategoryTheory.ShortComplex.mapCyclesIso_hom_iCycles`. Its compatibility with the
*projection* `homologyπ` onto homology is not in Mathlib; it is proved, and transferred to
`HomologicalComplex.cycles`, in
`StacksFrontier/Homology/DerivedCategory/MapCyclesHomologyPi.lean`. This file only reads that at
the twist.

## References

* [Stacks Project, Tag 0BQR](https://stacks.math.columbia.edu/tag/0BQR)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 05NE](https://stacks.math.columbia.edu/tag/05NE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Ample

universe u

namespace DCAG.AmpleNonvanishing

/-- **Tensoring on the right with a fixed `𝒪_X`-module is additive**, at the scheme spelling of
the structure sheaf. `DCAG.AmpleNonvanishing.sheafTensor_additive` is the additivity of the
bifunctor itself; this reads it at one fixed right factor, where the action on morphisms is
`f ↦ (sheafTensor.map f).app L` and the passage is `NatTrans.app_add`. -/
instance sheafTensorFlipObj_additive (X : Scheme.{u}) (L : X.Modules) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor X.toRingedSpace.sheaf).flip.obj L).Additive where
  map_add := by
    intro M N f g
    change ((DCAG.SheafOfModules.Tensor.sheafTensor X.toRingedSpace.sheaf).map (f + g)).app L = _
    rw [Functor.map_add]
    rfl

/-- **Tensoring on the right with an invertible `𝒪_X`-module is an exact functor.** An invertible
module is flat (`DCAG.AmpleNonvanishing.isFlat_of_isInvertibleModule`, from [Stacks, Tag 05NE]),
and `AlgebraicGeometry.SheafOfModules.IsFlat` is by definition the exactness of this very
functor — `DCAG.SheafOfModules.exactFunctor_sheafTensorFlip_of_isFlat` is the identity. -/
theorem exactFunctor_sheafTensorFlipObj_of_isInvertibleModule (X : Scheme.{u}) (L : X.Modules)
    [IsInvertibleModule X L] :
    exactFunctor _ _
      ((DCAG.SheafOfModules.Tensor.sheafTensor X.toRingedSpace.sheaf).flip.obj L) :=
  DCAG.SheafOfModules.exactFunctor_sheafTensorFlip_of_isFlat _ L
    (isFlat_of_isInvertibleModule X L)

/-- **The cohomology sheaves of the twist by an invertible module are the twists of the cohomology
sheaves.** For every complex `K` of `𝒪_X`-modules, every invertible `𝒪_X`-module `L` and every
`p`,

`H^p(p ↦ K^p ⊗_{𝒪_X} L) ≅ H^p(K) ⊗_{𝒪_X} L`.

`DCAG.AmpleNonvanishing.termwiseTwist` is `- ⊗ L` applied degreewise, so this is
`DCAG.DerivedCategoryHomology.mapHomologicalComplexHomologyIso` for that functor, whose
exactness is `DCAG.AmpleNonvanishing.exactFunctor_sheafTensorFlipObj_of_isInvertibleModule`. It
is natural in `K`, being a component of a natural isomorphism of functors.

Through `DCAG.AmpleNonvanishing.derivedTensorSingleInvertibleTermwiseIso` this reads as
`H^p(K ⊗^𝐋_{𝒪_X} L[0]) ≅ H^p(K) ⊗ L`, which is the step of [Stacks, Tag 0BQR] that lets a class
nonzero in the `p`-th cohomology sheaf of `K` be followed through the twist. -/
def termwiseTwistHomologyIso (X : Scheme.{u}) (L : X.Modules) [IsInvertibleModule X L]
    (K : DCAG.Duality.TensorComplex X) (p : ℤ) :
    (termwiseTwist X L K).homology p ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor X.toRingedSpace.sheaf).obj
        (K.homology p)).obj L :=
  letI hex := exactFunctor_sheafTensorFlipObj_of_isInvertibleModule X L
  letI : PreservesFiniteLimits
      ((DCAG.SheafOfModules.Tensor.sheafTensor X.toRingedSpace.sheaf).flip.obj L) := hex.1
  letI : PreservesFiniteColimits
      ((DCAG.SheafOfModules.Tensor.sheafTensor X.toRingedSpace.sheaf).flip.obj L) := hex.2
  (DCAG.DerivedCategoryHomology.mapHomologicalComplexHomologyIso
    ((DCAG.SheafOfModules.Tensor.sheafTensor X.toRingedSpace.sheaf).flip.obj L)
    (ComplexShape.up ℤ) p).app K

end DCAG.AmpleNonvanishing

end
