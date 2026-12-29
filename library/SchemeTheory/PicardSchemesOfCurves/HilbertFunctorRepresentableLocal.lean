/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorRepresentableLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctorFpqcSheaf
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.LocalAtTarget

/-!
# Representing the Hilbert functor of points by a universal family, locally on the base

Let `X` be a scheme over `S`. A scheme `H` over `S` together with a degree-`d` Hilbert family
`U` in `X` over `H` represents the degree-`d` Hilbert functor as soon as pulling `U` back along
morphisms `T ⟶ H` is a bijection onto the degree-`d` families over `T`, for every `S`-scheme
`T`. This file proves that this bijectivity may be checked locally on `T`: it suffices that two
morphisms classifying the same family agree near every point, and that every family is,
near every point, the pullback of `U`. It also records that being a Hilbert family is local on
the base.

## Main definitions

* `DCAG.Hilbert.Over.restrict` — the open subscheme of an `S`-scheme, as an `S`-scheme.

## Implementation notes

The gluing of the local classifying morphisms is `AlgebraicGeometry.Scheme.Cover.glueMorphisms`
for the open cover of `T` by the given neighbourhoods; that the glued morphism classifies the
given family is the separatedness of the Hilbert functor for flat covers,
`DCAG.Hilbert.hilbertFamily_ext_of_baseChange_eq`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Hilbert

variable {S : Scheme.{u}}

/-- An open subscheme of an `S`-scheme, as an `S`-scheme. -/
abbrev Over.restrict (T : Over S) (V : T.left.Opens) : Over S := Over.mk (V.ι ≫ T.hom)

/-- The inclusion of an open subscheme, as a morphism of `S`-schemes. -/
abbrev Over.restrictι (T : Over S) (V : T.left.Opens) : Over.restrict T V ⟶ T :=
  Over.homMk V.ι rfl

end DCAG.Hilbert

end
