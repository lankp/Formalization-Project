/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedTildeEquivalence/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.DerivedCategories.DerivedGlobalSections
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact
import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.Exactness
import Preliminaries.ModulesOnSites.Sheaf.Abelian
import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs

/-!
# Derived global sections of complexes with quasi-coherent cohomology

Let `X` be a scheme over a commutative ring `A`. The functor `RΓ(X, -) : D(𝒪_X) ⥤ D(A)` is
triangulated, and so is its restriction to `D_QCoh(𝒪_X)` for `X = Spec A`. The complex of global
sections of a complex maps to its derived global sections.

## Main definitions

* `AlgebraicGeometry.derivedGlobalSectionsQuasicoherent`: `RΓ(Spec R, -)` on `D_QCoh(𝒪_{Spec R})`.
* `AlgebraicGeometry.globalSectionsComplexComparison`,
  `AlgebraicGeometry.globalSectionsComplexComparisonNatTrans`: the comparison
  `Q(Γ(X, K)) ⟶ RΓ(X, Q(K))`, for one complex and as a natural transformation.
* `AlgebraicGeometry.tildeGlobalSectionsComplexUnit`: the unit `M ⟶ Γ(Spec R, M̃)` for complexes.

## Main results

* `AlgebraicGeometry.derivedGlobalSectionsOver_isTriangulated`: `RΓ(X, -)` is triangulated.
* `AlgebraicGeometry.derivedGlobalSectionsQuasicoherent_isTriangulated`: so is its restriction to
  `D_QCoh(𝒪_{Spec R})`.

## References

* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w₁ w₂ u

namespace AlgebraicGeometry

/-! ### Exactness of unbounded derived global sections -/

section Triangulated

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} A)]

/-- Derived global sections `RΓ(X, -) : D(𝒪_X) ⥤ D(A)` commute with the shift, by the structure of a
right derived functor. -/
instance instCommShiftDerivedGlobalSectionsOver : (derivedGlobalSectionsOver f).CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift (derivedGlobalSectionsOver f)
    (derivedGlobalSectionsOverUnit f)
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) ℤ

/-- Derived global sections `RΓ(X, -) : D(𝒪_X) ⥤ D(A)` are a triangulated functor. -/
instance derivedGlobalSectionsOver_isTriangulated :
    (derivedGlobalSectionsOver f).IsTriangulated :=
  DCAG.DerivedFunctor.isTriangulated_of_isRightDerivedFunctor
    (Scheme.Modules.exists_quasiIso_isKInjective X) _ _ _

/-! ### The degreewise comparison maps -/

/-- The canonical map from the complex of global sections of a complex of `𝒪_X`-modules to its
derived global sections. -/
def globalSectionsComplexComparison (K : CochainComplex X.Modules ℤ) :
    DerivedCategory.Q.obj
        (((globalSectionsOver f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶
      (derivedGlobalSectionsOver f).obj (DerivedCategory.Q.obj K) :=
  (DerivedCategory.quotientCompQhIso (ModuleCat.{u} A)).inv.app _ ≫
    DerivedCategory.Qh.map
      (((globalSectionsOver f).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K) ≫
    (derivedGlobalSectionsOverUnit f).app
      ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj K) ≫
    (derivedGlobalSectionsOver f).map
      ((DerivedCategory.quotientCompQhIso X.Modules).hom.app K)

/-- `globalSectionsComplexComparison` as a natural transformation `Γ(X, -) ⋙ Q ⟶ Q ⋙ RΓ(X, -)`. -/
def globalSectionsComplexComparisonNatTrans :
    (globalSectionsOver f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ derivedGlobalSectionsOver f :=
  Functor.whiskerLeft _ (DerivedCategory.quotientCompQhIso (ModuleCat.{u} A)).inv ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight
      (((globalSectionsOver f).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv)
      DerivedCategory.Qh ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ))
      (derivedGlobalSectionsOverUnit f) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (DerivedCategory.quotientCompQhIso X.Modules).hom
      (derivedGlobalSectionsOver f)

/-- The component of `globalSectionsComplexComparisonNatTrans` at `K` is
`globalSectionsComplexComparison f K`. -/
@[simp]
lemma globalSectionsComplexComparisonNatTrans_app (K : CochainComplex X.Modules ℤ) :
    (globalSectionsComplexComparisonNatTrans f).app K = globalSectionsComplexComparison f K := by
  simp [globalSectionsComplexComparisonNatTrans, globalSectionsComplexComparison]

end Triangulated

variable (R : CommRingCat.{u}) [HasDerivedCategory.{w₁} (Spec R).Modules]
  [HasDerivedCategory.{w₂} (ModuleCat.{u} R)]

/-- Mathlib's functor of global sections `moduleSpecΓFunctor` is `globalSectionsOver` for the
identity of `Spec R`. -/
def moduleSpecΓIsoGlobalSectionsOver :
    moduleSpecΓFunctor (R := R) ≅ globalSectionsOver (𝟙 (Spec R)) :=
  Iso.refl _

/-- The unit `M ⟶ Γ(Spec R, M̃)` of `AlgebraicGeometry.tilde.adjunction` on cochain complexes of
`R`-modules. -/
def tildeGlobalSectionsComplexUnit :
    𝟭 (CochainComplex (ModuleCat.{u} R) ℤ) ⟶
      (tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex (ComplexShape.up ℤ) :=
  (Functor.mapHomologicalComplexIdIso (ModuleCat.{u} R) (ComplexShape.up ℤ)).inv ≫
    NatTrans.mapHomologicalComplex
      ((tilde.adjunction (R := R)).unit ≫
        Functor.whiskerLeft (tilde.functor R) (moduleSpecΓIsoGlobalSectionsOver R).hom)
      (ComplexShape.up ℤ) ≫
    (Functor.mapHomologicalComplexCompIso
      (Iso.refl (tilde.functor R ⋙ globalSectionsOver (𝟙 (Spec R)))) (ComplexShape.up ℤ)).inv

/-- The unit `M ⟶ Γ(Spec R, M̃)` is an isomorphism for every cochain complex `M`. -/
instance tildeGlobalSectionsComplexUnit_isIso : IsIso (tildeGlobalSectionsComplexUnit R) := by
  have h : IsIso ((tilde.adjunction (R := R)).unit ≫
      Functor.whiskerLeft (tilde.functor R) (moduleSpecΓIsoGlobalSectionsOver R).hom) :=
    inferInstance
  have h' : IsIso (NatTrans.mapHomologicalComplex ((tilde.adjunction (R := R)).unit ≫
      Functor.whiskerLeft (tilde.functor R) (moduleSpecΓIsoGlobalSectionsOver R).hom)
      (ComplexShape.up ℤ)) :=
    (NatIso.mapHomologicalComplex (asIso ((tilde.adjunction (R := R)).unit ≫
      Functor.whiskerLeft (tilde.functor R) (moduleSpecΓIsoGlobalSectionsOver R).hom))
      (ComplexShape.up ℤ)).isIso_hom
  dsimp only [tildeGlobalSectionsComplexUnit]
  infer_instance

/-- Derived global sections `D_QCoh(𝒪_{Spec R}) ⥤ D(R)` on an affine scheme [Stacks, Tag 06Z0]. -/
def derivedGlobalSectionsQuasicoherent :
    (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).FullSubcategory ⥤
      DerivedCategory (ModuleCat.{u} R) :=
  (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).ι ⋙
      derivedGlobalSectionsOver (𝟙 (Spec R))

/-- Derived global sections on `D_QCoh(𝒪_{Spec R})` commute with the shift. -/
instance instCommShiftDerivedGlobalSectionsQuasicoherent :
    (derivedGlobalSectionsQuasicoherent R).CommShift ℤ :=
  inferInstanceAs (((DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).ι ⋙
      derivedGlobalSectionsOver (𝟙 (Spec R))).CommShift ℤ)

/-- Derived global sections on `D_QCoh(𝒪_{Spec R})` are a triangulated functor. -/
instance derivedGlobalSectionsQuasicoherent_isTriangulated :
    (derivedGlobalSectionsQuasicoherent R).IsTriangulated :=
  inferInstanceAs (((DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).ι ⋙
      derivedGlobalSectionsOver (𝟙 (Spec R))).IsTriangulated)

end AlgebraicGeometry

end
