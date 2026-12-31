/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpaceYoneda
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SchemeModule.Defs
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Ext
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.RegularLocalRing
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.SetTheory.Cutoff
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.Divisors.CartierAffineLocal.Basic
public import SchemeTheory.Divisors.EffectiveCartier.SumPullback
public import SchemeTheory.Divisors.IdealSheafPullbackComap
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.Divisors.RegularImmersion.FlatCartierFibre
public import SchemeTheory.Divisors.RegularImmersion.RelativeSum
public import SchemeTheory.GroupoidSchemes.PoincareSheaf.Defs
public import SchemeTheory.MorphismsOfSchemes.AffineSpaceImmersion.Projective
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.FibreDegreeFinrank
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Finrank
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.PointAddition
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.ZariskiSheaf
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.DegreeOverField
public import SchemeTheory.PropertiesOfSchemes.RegularStalk
public import SchemeTheory.Varieties.Smooth.Regular
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Defs

/-!
# The Poincaré bundle and the points of an elliptic curve, on algebraic spaces

Let `A` be a scheme of finite type over a field `k` whose spectrum lies in the site.  This file
defines `A` and `A ×_k A` as algebraic spaces, the complex on `A ×_k A` given by a module on the
scheme `A ×_k A`, in particular by the Poincaré sheaf `𝒫` of an abelian variety of dimension one,
and the sheaf `𝒪_a` of a rational point `a` of `A`.  It holds definitions only.

## Main definitions

* `DCAG.Examples.overObject`, `DCAG.Examples.overHom`: `A` and its structure
  morphism, in the site.
* `DCAG.Examples.squareSpaceIso`, `DCAG.Examples.squareSchemeIso`: the algebraic
  space `A ×_k A` is represented by the scheme `A ×_k A`.
* `DCAG.Examples.squareModule`: the complex on the algebraic space `A ×_k A` of a module on
  the scheme `A ×_k A`.
* `DCAG.Examples.poincareKernel`: `𝒫` as a kernel on the algebraic space `A ×_k A`.
* `DCAG.Examples.pointSpaceHom`: a rational point `a`, as a morphism `Spec k ⟶ A` of
  algebraic spaces.
* `DCAG.Examples.spacePoint`: the point of `|A|` of a rational point.
* `DCAG.Examples.pointSheaf`: the sheaf `𝒪_a`.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Example 5.3.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace DCAG.IntegralTransform

namespace DCAG.Examples

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] BigFppfSite.hasPullbacks_schemes
  Space.preservesLimitsOfShape_walkingCospan_toScheme

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} (hS : B.Contains S) {k : Type u} [Field k]
  (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S) (A : Over (Spec (.of k)))

section FiniteType

variable [LocallyOfFiniteType A.hom] [QuasiCompact A.hom]

/-! ### The scheme and its square -/

/-- The scheme `A` over `k`, as an object of the site. An abbreviation, so that its underlying
scheme is `A.left` for unification. -/
abbrev overObject : BigFppfOver B S hS :=
  Over.mk (⟨A.hom ≫ σ⟩ : B.obj (Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
    A.hom hk) ⟶ B.obj hS)

/-- The structure morphism `A ⟶ Spec k`, as a morphism of the site. An abbreviation, as for
`overObject`. -/
abbrev overHom : overObject hS hk σ A ⟶ AlgebraicSpace.fieldObject hS hk σ :=
  Over.homMk ⟨A.hom⟩ rfl

/-- The fibre product `A ×_k A` in the site. -/
abbrev squareObject : BigFppfOver B S hS :=
  pullback (overHom hS hk σ A) (overHom hS hk σ A)

/-- The scheme underlying the fibre product in the site is the product of schemes over `k`. -/
def squareSchemeIso :
    (BigFppfOver.toScheme B S hS).obj (squareObject hS hk σ A) ≅ (A ⊗ A).left :=
  PreservesPullback.iso (BigFppfOver.toScheme B S hS) (overHom hS hk σ A) (overHom hS hk σ A)

/-- The fibre product of the algebraic spaces is represented by the fibre product in the site. -/
def squareSpaceIso :
    pullback (schemeSpaceMap (overHom hS hk σ A)) (schemeSpaceMap (overHom hS hk σ A)) ≅
      schemeSpace (squareObject hS hk σ A) :=
  (isPullback_schemeSpaceMap_iff.2 (IsPullback.of_hasPullback _ _)).isoPullback.symm

/-- The complex on the algebraic space `A ×_k A` given by a module on the scheme `A ×_k A`, in
degree zero.  An abbreviation, so that the results on `schemeModule` apply. -/
abbrev squareModule (M : SheafOfModules.{u} (structureSheafRing (A ⊗ A).left.toRingedSpace)) :
    D B S hS (pullback (schemeSpaceMap (overHom hS hk σ A)) (schemeSpaceMap (overHom hS hk σ A))) :=
  schemeModule (squareSpaceIso hS hk σ A).hom (squareSchemeIso hS hk σ A).hom M

/-! ### Rational points -/

variable {A} (a : 𝟙_ (Over (Spec (.of k))) ⟶ A)

/-- A rational point `a` of `A`, as a morphism `Spec k ⟶ A` of the site.  An abbreviation, so that
it is this morphism of schemes. -/
abbrev pointSiteHom : AlgebraicSpace.fieldObject hS hk σ ⟶ overObject hS hk σ A :=
  Over.homMk ⟨a.left⟩ (by
    have h : a.left ≫ A.hom = 𝟙 _ := Over.w a
    ext1
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) h).trans (Category.id_comp σ)))

/-- A rational point `a` of `A`, as a morphism `Spec k ⟶ A` of algebraic spaces. -/
abbrev pointSpaceHom :
    schemeSpace (AlgebraicSpace.fieldObject hS hk σ) ⟶ schemeSpace (overObject hS hk σ A) :=
  schemeSpaceMap (pointSiteHom hS hk σ a)

/-- The point of `|A|` of a rational point `a` of `A`. -/
def spacePoint : Pts (schemeSpace (overObject hS hk σ A)) :=
  (pointsEquivScheme B S hS (overObject hS hk σ A)).symm (a.left (IsLocalRing.closedPoint k))

/-- The sheaf `𝒪_a` of a rational point `a` of `A`: the direct image of `𝒪_{Spec k}` under `a`. -/
def pointSheaf : D B S hS (schemeSpace (overObject hS hk σ A)) :=
  (push (pointSpaceHom hS hk σ a)).obj (structureObj _)

end FiniteType

/-! ### The Poincaré bundle -/

variable [GrpObj A] [AlgebraicGeometry.IsAbelianVariety k A]

/-- The Poincaré sheaf `𝒫` of an abelian variety `A` of dimension one, as a complex in degree zero
on the algebraic space `A ×_k A`.  The dimension is not a hypothesis of the definition; the results
on `𝒫` assume it. -/
def poincareKernel :
    D B S hS (pullback (schemeSpaceMap (overHom hS hk σ A)) (schemeSpaceMap (overHom hS hk σ A))) :=
  squareModule hS hk σ A (DCAG.Groupoids.poincareSheaf A)

end DCAG.Examples
