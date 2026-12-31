/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricStalkAffineHenselization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModuleStalk
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import Preliminaries.SitesAndSheaves.Simplicial.AbelianLowerShriek.Exact

/-!
# Global functions of an affine scheme on its small étale site

## Main definitions

* `AlgebraicGeometry.Space.representedAffineTopChart`: the scheme $U$ as an étale chart of $h_U$.
* `AlgebraicGeometry.Space.representedAffineTopChartSection`: a global function of $U$ as a section
  of the structure sheaf over this chart.

## Main results

* `AlgebraicGeometry.Space.structureMap_app_top_eq`: this section is the image of the function under
  the structure map.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- The scheme $U$, as an open of itself and an étale chart of the algebraic space $h_U$. -/
noncomputable abbrev representedAffineTopChart : SmallEtale B S hS (yoneda.obj U) :=
  (representedSmallEtaleEquivalence B S hS U).inverse.obj
    (_root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⊤)

variable [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]

/-- A global function of $U$ as a section of the structure sheaf of $h_U$ over the chart $U$. -/
noncomputable def representedAffineTopChartSection (a : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :
    (smallEtaleRingSheaf B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)).obj.obj
      (op (representedAffineTopChart B S hS U)) :=
  ((structurePresheaf B S hS (yoneda.obj U)).map
    (toSelfChart B S hS U (representedAffineTopChart B S hS U)).op).hom a

/-- The product of a section of a sheaf of rings and a section of a sheaf of modules over it. -/
def sheafSectionSmul {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} (F : SheafOfModules.{u} R) (V : C) (r : R.obj.obj (op V))
    (t : F.val.obj (op V)) : F.val.obj (op V) := r • t

/-- The composite $\Gamma(U) \to \Gamma(\operatorname{Spec}\Gamma(U)) \to \Gamma(U)$ is the
identity. -/
theorem toSpecΓ_app_top_ΓSpecIso_inv (a : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :
    (((BigFppfOver.toScheme B S hS).obj U).isoSpec.hom.app ⊤).hom
      ((Scheme.ΓSpecIso Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)).inv.hom a) = a := by
  rw [Scheme.isoSpec_hom]
  change ((Scheme.ΓSpecIso _).inv ≫ Scheme.Hom.appTop _).hom a = a
  exact congrArg (fun φ ↦ φ.hom a)
    ((congrArg ((Scheme.ΓSpecIso _).inv ≫ ·) (Scheme.toSpecΓ_appTop _)).trans (Iso.inv_hom_id _))

/-- The image of a global function of $U$ in the structure sheaf of $h_U$ over the chart $U$ is its
section `representedAffineTopChartSection`. -/
theorem structureMap_app_top_eq (a : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :
    ((_root_.AlgebraicGeometry.SmallEtale.structureMap (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property).hom.app (op ⊤)).hom
    ((((BigFppfOver.toScheme B S hS).obj U).isoSpec.hom.app ⊤).hom
      ((Scheme.ΓSpecIso Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)).inv.hom a)) =
      representedAffineTopChartSection B S hS U a := by
  rw [toSpecΓ_app_top_ΓSpecIso_inv, SmallEtale.structureMap_hom_app]
  change _ = ((⊤ : ((BigFppfOver.toScheme B S hS).obj U).Opens).ι.appTop).hom a
  exact congrArg (fun φ ↦ φ.hom a)
    ((Scheme.Opens.topIso_inv _).trans (Scheme.Opens.ι_appTop _).symm)

end AlgebraicGeometry.Space
