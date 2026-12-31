/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.TwistedInverseImage.QuasiCoherentPullback
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
import Preliminaries.DerivedCategories.Functors.NatTransOfResolutions
public import Preliminaries.DerivedCategories.RightExactHomologyComparison

/-!
# The cohomology sheaves of a derived pullback: existence of the comparison

For a morphism `f` of schemes and an object `M` of the derived category there is a canonical map
$f^*H^m(M) \to H^m(\mathbf{L}f^*M)$.  On a complex `P` it is determined by the two canonical maps
$f^*H^m(P) \to H^m(f^*P)$ and $\mathbf{L}f^*P \to f^*P$.

## Main definitions

* `DCAG.Duality.derivedPullbackCounit`: the map $\mathbf{L}f^*P \to f^*P$.
* `DCAG.Duality.homologyMapPullback`: the map $f^*H^m(P) \to H^m(f^*P)$.

## Main results

* `DCAG.Duality.existsUnique_cohomologyPullbackMap`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9 (1).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace DCAG.Duality

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The canonical map $\mathbf{L}f^*P \to f^*P$, natural in the complex `P`: AxiomMath's
`DCAG.Duality.pullbackComparisonOnComplex`. -/
def derivedPullbackCounit : DerivedCategory.Q ⋙ derivedPullback f ⟶
    (Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  Functor.whiskerRight (DerivedCategory.quotientCompQhIso Y.Modules).inv (derivedPullback f) ≫
    Functor.whiskerLeft (HomotopyCategory.quotient Y.Modules (ComplexShape.up ℤ))
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison
        f.toLRSHom.toShHom) ≫
    Functor.whiskerRight ((Scheme.Modules.pullback f).mapHomotopyCategoryFactors
      (ComplexShape.up ℤ)).hom DerivedCategory.Qh ≫
    Functor.whiskerLeft ((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ))
      (DerivedCategory.quotientCompQhIso X.Modules).hom

/-- The component of `derivedPullbackCounit` at `P` is AxiomMath's `pullbackComparisonOnComplex`. -/
theorem derivedPullbackCounit_app (P : CochainComplex Y.Modules ℤ) :
    (derivedPullbackCounit f).app P = pullbackComparisonOnComplex f P := rfl

/-- The map $\mathbf{L}f^*P \to f^*P$ is an isomorphism if `P` is K-flat. -/
theorem isIso_derivedPullbackCounit_app {P : CochainComplex Y.Modules ℤ}
    (hP : DCAG.Cohomology.KFlatDerivedPullback.KFlatComplex Y.toSheafedSpace P) :
    IsIso ((derivedPullbackCounit f).app P) :=
  isIso_pullbackComparisonOnComplex_of_kFlat f P hP

/-- The canonical map $f^*H^m(P) \to H^m(f^*P)$, natural in the complex `P`. -/
def homologyMapPullback (m : ℤ) :
    HomologicalComplex.homologyFunctor Y.Modules (ComplexShape.up ℤ) m ⋙
      Scheme.Modules.pullback f ⟶
    (Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      HomologicalComplex.homologyFunctor X.Modules (ComplexShape.up ℤ) m where
  app P := (Scheme.Modules.pullback f).homologyComparisonRightExactHomologyComparison P m
  naturality _ _ φ :=
    (Scheme.Modules.pullback f).homologyComparison_naturality_rightExactHomologyComparison m φ

/-- There is exactly one natural map $f^*H^m(M) \to H^m(\mathbf{L}f^*M)$ which, for a complex `P`,
is compatible with the canonical maps $f^*H^m(P) \to H^m(f^*P)$ and $\mathbf{L}f^*P \to f^*P$. -/
theorem existsUnique_cohomologyPullbackMap (m : ℤ) :
    ∃! τ : DerivedCategory.homologyFunctor Y.Modules m ⋙ Scheme.Modules.pullback f ⟶
        derivedPullback f ⋙ DerivedCategory.homologyFunctor X.Modules m,
      ∀ P : CochainComplex Y.Modules ℤ,
        τ.app (DerivedCategory.Q.obj P) ≫
            (DerivedCategory.homologyFunctor X.Modules m).map ((derivedPullbackCounit f).app P) ≫
              (DerivedCategory.homologyFunctorFactors X.Modules m).hom.app _ =
          (Scheme.Modules.pullback f).map
            ((DerivedCategory.homologyFunctorFactors Y.Modules m).hom.app P) ≫
              (homologyMapPullback f m).app P := by
  refine DerivedCategory.existsUnique_natTrans_of_resolutions
    (F := DerivedCategory.homologyFunctor Y.Modules m ⋙ Scheme.Modules.pullback f)
    (G := derivedPullback f ⋙ DerivedCategory.homologyFunctor X.Modules m)
    (A := Y.Modules)
    (fun P : CochainComplex Y.Modules ℤ ↦
      DCAG.Cohomology.KFlatDerivedPullback.KFlatComplex Y.toSheafedSpace P) (fun K ↦ ?_)
    ((Scheme.Modules.pullback f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      HomotopyCategory.homologyFunctor X.Modules (ComplexShape.up ℤ) m)
    (Functor.isoWhiskerRight ((Scheme.Modules.pullback f).mapHomotopyCategoryFactors
        (ComplexShape.up ℤ)) (HomotopyCategory.homologyFunctor X.Modules (ComplexShape.up ℤ) m) ≪≫
      Functor.isoWhiskerLeft ((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ))
        (HomotopyCategory.homologyFunctorFactors X.Modules (ComplexShape.up ℤ) m))
    (Functor.whiskerRight (DerivedCategory.homologyFunctorFactors Y.Modules m).hom
      (Scheme.Modules.pullback f) ≫ homologyMapPullback f m)
    (Functor.whiskerRight (derivedPullbackCounit f)
      (DerivedCategory.homologyFunctor X.Modules m) ≫
      Functor.whiskerLeft ((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ))
        (DerivedCategory.homologyFunctorFactors X.Modules m).hom)
    (fun P hP ↦ ?_)
  · obtain ⟨P, s, hP, -, hs, -⟩ :=
      DCAG.Cohomology.KFlatDerivedPullback.exists_kFlatResolution Y.toSheafedSpace K
    exact ⟨P, hP, s, hs⟩
  · have h := isIso_derivedPullbackCounit_app f hP
    exact IsIso.comp_isIso' ((DerivedCategory.homologyFunctor X.Modules m).mapIso
      (@asIso _ _ _ _ _ h)).isIso_hom inferInstance

end DCAG.Duality
