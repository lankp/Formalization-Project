/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/QuasiCoherent/AffineTildeComplexes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde

/-!
# Complexes of associated sheaves

For a homomorphism `f : R ⟶ S` of commutative rings and a complex `M` of `R`-modules, the inverse
image of the complex of associated sheaves is the complex of sheaves associated with `S ⊗[R] M`.

## Main definitions

* `DCAG.DerivedPullback.mapHomologicalComplexCompFactors`: a functor on complexes that factors
  through the homotopy category does so after an additive functor.
* `AlgebraicGeometry.tildePullbackComplexIso`: the isomorphism of complexes.

## Implementation notes

The module does not import the choice of derived category in
`Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`: it is used with two choices.

## References

* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe v₁ v₂ v₃ u₁ u₂ u₃ u

namespace DCAG.DerivedPullback

/-- If a functor `H` on complexes of `B` factors through the homotopy category, so does the
composition of `G` on complexes with `H`, for an additive functor `G : A ⥤ B`. -/
def mapHomologicalComplexCompFactors
    {A : Type u₁} [Category.{v₁} A] [Preadditive A]
    {B : Type u₂} [Category.{v₂} B] [Preadditive B]
    {D : Type u₃} [Category.{v₃} D]
    (G : A ⥤ B) [G.Additive]
    (H : CochainComplex B ℤ ⥤ D) (Hh : HomotopyCategory B (ComplexShape.up ℤ) ⥤ D)
    (e : HomotopyCategory.quotient B (ComplexShape.up ℤ) ⋙ Hh ≅ H) :
    HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙
        (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Hh) ≅
      G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ H :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)) Hh ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (G.mapHomologicalComplex (ComplexShape.up ℤ)) e

end DCAG.DerivedPullback

namespace AlgebraicGeometry

variable (R S : CommRingCat.{u}) (f : R ⟶ S)

/-- Extension of scalars is additive. -/
local instance extendScalarsSpec_additive :
    (ModuleCat.extendScalars.{u, u, u} f.hom).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f.hom).left_adjoint_additive

/-- The inverse image under `Spec f` of the complex of sheaves associated with `M` is the complex
associated with `S ⊗[R] M` ([Stacks, Tag 01I9], degree by degree). -/
@[ega "III 6.4.4"]
def tildePullbackComplexIso :
    (tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (Scheme.Modules.pullback (Spec.map f)).mapHomologicalComplex
          (ComplexShape.up ℤ) ≅
      (ModuleCat.extendScalars.{u, u, u} f.hom).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (tilde.functor S).mapHomologicalComplex (ComplexShape.up ℤ) :=
  (Functor.mapHomologicalComplexCompIso
      (Iso.refl (tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map f)))
      (ComplexShape.up ℤ)) ≪≫
    NatIso.mapHomologicalComplex (pullbackTildeIso R S f) (ComplexShape.up ℤ) ≪≫
    (Functor.mapHomologicalComplexCompIso
      (Iso.refl (ModuleCat.extendScalars.{u, u, u} f.hom ⋙ tilde.functor S))
      (ComplexShape.up ℤ)).symm

end AlgebraicGeometry
