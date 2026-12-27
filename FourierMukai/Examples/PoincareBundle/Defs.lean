/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Defs
public import FourierMukai.AlgebraicSpace.SchemeModule.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.GroupScheme.PoincareSheaf.Defs
public import FourierMukai.IntegralTransform.Kernels.Defs
public import StacksFrontier.AlgebraicGeometry.Quot.CurveDeformationsSchemes
public import StacksFrontier.AlgebraicGeometry.Size.Cutoff
public import StacksFrontier.AlgebraicGeometry.Spaces.PointsAndCoverings.RelativeProperties

/-!
# The Poincaré bundle and the points of an elliptic curve, on algebraic spaces

Let `A` be a scheme of finite type over a field `k` whose spectrum lies in the site.  This file
defines `A` and `A ×_k A` as algebraic spaces, the complex on `A ×_k A` given by a module on the
scheme `A ×_k A`, in particular by the Poincaré sheaf `𝒫` of an abelian variety of dimension one,
and the sheaf `𝒪_a` of a rational point `a` of `A`.  It holds definitions only.

## Main definitions

* `FourierMukai.Examples.overObject`, `FourierMukai.Examples.overHom`: `A` and its structure
  morphism, in the site.
* `FourierMukai.Examples.squareSpaceIso`, `FourierMukai.Examples.squareSchemeIso`: the algebraic
  space `A ×_k A` is represented by the scheme `A ×_k A`.
* `FourierMukai.Examples.squareModule`: the complex on the algebraic space `A ×_k A` of a module on
  the scheme `A ×_k A`.
* `FourierMukai.Examples.poincareKernel`: `𝒫` as a kernel on the algebraic space `A ×_k A`.
* `FourierMukai.Examples.pointSpaceHom`: a rational point `a`, as a morphism `Spec k ⟶ A` of
  algebraic spaces.
* `FourierMukai.Examples.spacePoint`: the point of `|A|` of a rational point.
* `FourierMukai.Examples.pointSheaf`: the sheaf `𝒪_a`.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Example 5.3.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Space
open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform

namespace FourierMukai.Examples

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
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
  (isPullback_schemeSpaceMap (IsPullback.of_hasPullback _ _)).isoPullback.symm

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
  squareModule hS hk σ A (Stacks.Groupoids.poincareSheaf A)

end FourierMukai.Examples
