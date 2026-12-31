/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ClosedImmersionTwistedInverseImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.ClosedImmersion.ClosedQuotient
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportDerived
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionRightAdjointSheafHom
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SeparatedFiniteTypeNoetherian
public import Preliminaries.Tags.StacksAttribute
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardAnyModel

/-!
# The derived direct image along an affine morphism on `D_QCoh`

## Main definitions

* `DCAG.Duality.affineHomQuasiCoherentDerivedPushforward`: the restriction of `Ri_*` to `D_QCoh`,
  for an affine morphism `i`.

## Main results

* `DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_isAffineHom`: the derived direct
  image along an affine morphism of schemes preserves quasi-coherent cohomology.

## References

* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace DCAG.Duality

/-- **Derived direct image along an affine morphism of schemes preserves quasi-coherent
cohomology.** This is part (1) of [Stacks, Tag 08D5] for an affine morphism, read at the standard
derived category; it is what makes `Ri_*` restrict to `D_QCoh` with no hypothesis supplied, for
`i` a closed immersion.

It is the model-free
`AlgebraicGeometry.AnyModel.isQuasicoherent_homologyFunctor_derivedPushforward_of_isAffineHom`,
which being stated at an arbitrary chosen model of the two derived categories is available at the
model in force here. -/
theorem isQuasicoherent_homology_derivedPushforward_of_isAffineHom {Z W : Scheme.{u}} (i : Z ⟶ W)
    [IsAffineHom i] (K : quasiCoherentDerivedCategory Z) (n : ℤ) :
    ((DerivedCategory.homologyFunctor W.Modules n).obj
      ((derivedPushforward i).obj K.obj)).IsQuasicoherent :=
  AnyModel.isQuasicoherent_homologyFunctor_derivedPushforward_of_isAffineHom i K.obj K.2 n

/-- **The restriction of `Ri_*` to `D_QCoh` for an affine morphism of schemes**, with no
quasi-coherence hypothesis supplied: it is discharged by
`DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_isAffineHom`. A closed immersion is
affine, so this is the functor `Ri_* : D_QCoh(𝒪_Z) ⥤ D_QCoh(𝒪_W)` whose right adjoint is `i^!`. -/
abbrev affineHomQuasiCoherentDerivedPushforward {Z W : Scheme.{u}} (i : Z ⟶ W) [IsAffineHom i] :
    quasiCoherentDerivedCategory Z ⥤ quasiCoherentDerivedCategory W :=
  quasiCoherentDerivedPushforward i (isQuasicoherent_homology_derivedPushforward_of_isAffineHom i)

end DCAG.Duality

end
