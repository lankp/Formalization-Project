/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricStalkAffineHenselization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedSectionsHomology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkCohomologyMapAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAffineAssociatedModuleStalk
public import Preliminaries.ModulesOnSites.Sheaf.FlatStalk
public import Preliminaries.ModulesOnSites.Sheaf.StalkSemilinearComparison

/-!
# The geometric stalk ring of an affine representable space

Let `U` be an object of the big fppf site over `S` with affine underlying scheme and ring of
global functions `A`, and let `x̄` be a geometric point of `yoneda.obj U`. The ring map
`A ⟶ 𝒪_{x̄}` through which `A` acts on the geometric stalk of `A^~` is the germ map: an element
`a ∈ A` acts on `A^~ ≅ 𝒪` as multiplication by the global function `a`, and an endomorphism of
`𝒪` acts on its stalk by the germ of its value at `1`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- The chart of the small étale site of `yoneda.obj U` over which the sections functor of an
affine `U` is evaluated: the whole of the scheme underlying `U`, as an open subscheme. -/
noncomputable abbrev representedAffineTopChart : SmallEtale B S hS (yoneda.obj U) :=
  (representedSmallEtaleEquivalence B S hS U).inverse.obj
    (_root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⊤)

variable [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]

/-- The image of a global function on `U` in the structure sheaf over the top chart. -/
noncomputable def representedAffineTopChartSection (a : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :
    (smallEtaleRingSheaf B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)).obj.obj
      (op (representedAffineTopChart B S hS U)) :=
  ((structurePresheaf B S hS (yoneda.obj U)).map
    (toSelfChart B S hS U (representedAffineTopChart B S hS U)).op).hom a

/-- The action of a section of the ring sheaf on a section of a sheaf of modules. -/
def sheafSectionSmul {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} (F : SheafOfModules.{u} R) (V : C) (r : R.obj.obj (op V))
    (t : F.val.obj (op V)) : F.val.obj (op V) := r • t

/-- `Γ(U) ⟶ Γ(Spec Γ(U)) ⟶ Γ(U)` is the identity. -/
theorem toSpecΓ_app_top_ΓSpecIso_inv (a : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :
    (((BigFppfOver.toScheme B S hS).obj U).isoSpec.hom.app ⊤).hom
      ((Scheme.ΓSpecIso Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)).inv.hom a) = a := by
  rw [Scheme.isoSpec_hom]
  change ((Scheme.ΓSpecIso _).inv ≫ Scheme.Hom.appTop _).hom a = a
  rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
  rfl

/-- The image of a global function in the étale structure sheaf over the top chart, through the
action of `Γ(U)` on the sections functor, is its restriction along the morphism to the self
chart. -/
theorem structureMap_app_top_eq (a : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :
    ((_root_.AlgebraicGeometry.SmallEtale.structureMap (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property).hom.app (op ⊤)).hom
    ((((BigFppfOver.toScheme B S hS).obj U).isoSpec.hom.app ⊤).hom
      ((Scheme.ΓSpecIso Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)).inv.hom a)) =
      representedAffineTopChartSection B S hS U a := by
  rw [toSpecΓ_app_top_ΓSpecIso_inv, SmallEtale.structureMap_hom_app]
  change _ = ((⊤ : ((BigFppfOver.toScheme B S hS).obj U).Opens).ι.appTop).hom a
  simp only [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appTop]
  rfl

end AlgebraicGeometry.Space

end
