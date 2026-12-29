/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpaceYoneda
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SchemeModule
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.PoincareBundle.Defs

/-!
# A scheme of finite type over a field and its square, as algebraic spaces

Let `A` be a scheme of finite type over a field `k` whose spectrum lies in the site. Then `A` lies
in the site, and `A ×_k A` is represented by the fibre product of schemes. An invertible module on
the scheme `A ×_k A` gives a complex on the algebraic space `A ×_k A`, compatible with the inverse
images under the two projections and with the restriction along morphisms from schemes.

## Main results

* `DCAG.Examples.nonempty_squareModule_tensor_iso`,
  `DCAG.Examples.nonempty_squareModule_fst_iso`,
  `DCAG.Examples.nonempty_squareModule_snd_iso`,
  `DCAG.Examples.nonempty_pull_squareModule_iso`: the compatibilities.

## Tags

algebraic space, fibre product, invertible sheaf
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Space RingedSpaceModuleAdjunction
open DCAG.AlgebraicSpace

namespace DCAG.Examples

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] BigFppfSite.hasPullbacks_schemes
  Space.preservesLimitsOfShape_walkingCospan_toScheme

section Values

open DCAG.IntegralTransform

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} (hS : B.Contains S) {k : Type u} [Field k]
  (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S) (A : Over (Spec (.of k)))

section FiniteType

variable [LocallyOfFiniteType A.hom] [QuasiCompact A.hom]

/-- `squareSchemeIso` is the comparison of the fibre product with that of the schemes. -/
theorem squareSchemeIso_eq : squareSchemeIso hS hk σ A =
    PreservesPullback.iso (BigFppfOver.toScheme B S hS) (overHom hS hk σ A) (overHom hS hk σ A) :=
  rfl

/-- `squareSpaceIso` is the comparison of the fibre product with that of the site. -/
theorem squareSpaceIso_eq : squareSpaceIso hS hk σ A =
    (isPullback_schemeSpaceMap_iff.2 (IsPullback.of_hasPullback _ _)).isoPullback.symm :=
  rfl

variable {A} (a : 𝟙_ (Over (Spec (.of k))) ⟶ A)

/-- The point `spacePoint a` corresponds to the image of the closed point of `Spec k`. -/
theorem spacePoint_eq : spacePoint hS hk σ a =
    (pointsEquivScheme B S hS (overObject hS hk σ A)).symm (a.left (IsLocalRing.closedPoint k)) :=
  rfl

/-- The sheaf of a rational point is the pushforward of the structure sheaf of `Spec k`. -/
theorem pointSheaf_eq :
    pointSheaf hS hk σ a = (push (pointSpaceHom hS hk σ a)).obj (structureObj _) :=
  rfl

end FiniteType

variable [GrpObj A] [AlgebraicGeometry.IsAbelianVariety k A]

/-- The Poincaré kernel is the complex given by the Poincaré sheaf. -/
theorem poincareKernel_eq :
    poincareKernel hS hk σ A = squareModule hS hk σ A (DCAG.Groupoids.poincareSheaf A) :=
  rfl

end Values

/-- The identity of a scheme of the site represents the identity of its algebraic space. -/
theorem schemeSpaceMap_id {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    (U : BigFppfOver B S hS) : schemeSpaceMap (𝟙 U) = 𝟙 (schemeSpace U) :=
  ObjectProperty.hom_ext _ (yoneda.map_id U)

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} (hS : B.Contains S) {k : Type u} [Field k]
  (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S) (A : Over (Spec (.of k)))
  [LocallyOfFiniteType A.hom] [QuasiCompact A.hom]

/-- For a scheme `A` of finite type over a field `k`, the isomorphism from the fibre product in the
site to the scheme `A ×_k A` is compatible with the first projections. -/
theorem squareSchemeIso_hom_fst :
    (squareSchemeIso hS hk σ A).hom ≫ (fst A A).left =
      (BigFppfOver.toScheme B S hS).map (pullback.fst (overHom hS hk σ A) (overHom hS hk σ A)) := by
  rw [squareSchemeIso_eq]
  exact PreservesPullback.iso_hom_fst (BigFppfOver.toScheme B S hS) (overHom hS hk σ A)
    (overHom hS hk σ A)

/-- For a scheme `A` of finite type over a field `k`, the isomorphism from the fibre product in the
site to the scheme `A ×_k A` is compatible with the second projections. -/
theorem squareSchemeIso_hom_snd :
    (squareSchemeIso hS hk σ A).hom ≫ (snd A A).left =
      (BigFppfOver.toScheme B S hS).map (pullback.snd (overHom hS hk σ A) (overHom hS hk σ A)) := by
  rw [squareSchemeIso_eq]
  exact PreservesPullback.iso_hom_snd (BigFppfOver.toScheme B S hS) (overHom hS hk σ A)
    (overHom hS hk σ A)

/-- For a scheme `A` of finite type over a field `k`, the isomorphism between the algebraic space of
the fibre product `A ×_k A` of schemes and the fibre product of the algebraic spaces is compatible
with the first projections. -/
@[reassoc]
theorem squareSpaceIso_hom_fst :
    (squareSpaceIso hS hk σ A).hom ≫ schemeSpaceMap (pullback.fst _ _) =
      pullback.fst (schemeSpaceMap (overHom hS hk σ A)) (schemeSpaceMap (overHom hS hk σ A)) := by
  rw [squareSpaceIso_eq]
  exact IsPullback.isoPullback_inv_fst _

/-- For a scheme `A` of finite type over a field `k`, the isomorphism between the algebraic space of
the fibre product `A ×_k A` of schemes and the fibre product of the algebraic spaces is compatible
with the second projections. -/
@[reassoc]
theorem squareSpaceIso_hom_snd :
    (squareSpaceIso hS hk σ A).hom ≫ schemeSpaceMap (pullback.snd _ _) =
      pullback.snd (schemeSpaceMap (overHom hS hk σ A)) (schemeSpaceMap (overHom hS hk σ A)) := by
  rw [squareSpaceIso_eq]
  exact IsPullback.isoPullback_inv_snd _

/-- Isomorphic modules on `A ×_k A` give isomorphic complexes. -/
def squareModuleMapIso {M N : SheafOfModules.{u} (structureSheafRing (A ⊗ A).left.toRingedSpace)}
    (e : M ≅ N) : squareModule hS hk σ A M ≅ squareModule hS hk σ A N :=
  schemeModuleMapIso _ _ e

/-- The complex of `M ⊗ N`, for `N` invertible, is the derived tensor product. -/
theorem nonempty_squareModule_tensor_iso
    (M N : SheafOfModules.{u} (structureSheafRing (A ⊗ A).left.toRingedSpace))
    (hN : DCAG.SheafOfModules.IsInvertible (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf N) :
    Nonempty (squareModule hS hk σ A (DCAG.SheafOfModules.schemeTensor (A ⊗ A).left M N) ≅
      tensorObj (squareModule hS hk σ A M) (squareModule hS hk σ A N)) :=
  nonempty_schemeModule_tensor_iso _ _ M N hN

variable (L : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
  (hL : DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf L)

include hL in
/-- The complex of `p₁^*L` is the derived inverse image of `L` along the first projection. -/
theorem nonempty_squareModule_fst_iso :
    Nonempty (squareModule hS hk σ A ((modulePullback (fst A A).left.toLRSHom.toShHom).obj L) ≅
      (pull (pullback.fst (schemeSpaceMap (overHom hS hk σ A))
        (schemeSpaceMap (overHom hS hk σ A)))).obj
          (representedModuleSingle (overObject hS hk σ A) L)) :=
  nonempty_schemeModule_pullback_iso _ _ (T := overObject hS hk σ A) _ (fst A A).left
    (squareSchemeIso_hom_fst hS hk σ A) (squareSpaceIso_hom_fst hS hk σ A) L hL

include hL in
/-- The complex of `p₂^*L` is the derived inverse image of `L` along the second projection. -/
theorem nonempty_squareModule_snd_iso :
    Nonempty (squareModule hS hk σ A ((modulePullback (snd A A).left.toLRSHom.toShHom).obj L) ≅
      (pull (pullback.snd (schemeSpaceMap (overHom hS hk σ A))
        (schemeSpaceMap (overHom hS hk σ A)))).obj
          (representedModuleSingle (overObject hS hk σ A) L)) :=
  nonempty_schemeModule_pullback_iso _ _ (T := overObject hS hk σ A) _ (snd A A).left
    (squareSchemeIso_hom_snd hS hk σ A) (squareSpaceIso_hom_snd hS hk σ A) L hL

section Lift

variable {f' g' : overObject hS hk σ A ⟶ overObject hS hk σ A}

/-- A morphism `j = (f', g')` from `A` to the algebraic space `A ×_k A` is represented by the
morphism of the site with the same components. -/
theorem comp_squareSpaceIso_hom (w : f' ≫ overHom hS hk σ A = g' ≫ overHom hS hk σ A)
    {j : schemeSpace (overObject hS hk σ A) ⟶
      pullback (schemeSpaceMap (overHom hS hk σ A)) (schemeSpaceMap (overHom hS hk σ A))}
    (h₁ : j ≫ pullback.fst _ _ = schemeSpaceMap f')
    (h₂ : j ≫ pullback.snd _ _ = schemeSpaceMap g') :
    j ≫ (squareSpaceIso hS hk σ A).hom = schemeSpaceMap (pullback.lift f' g' w) := by
  refine (isPullback_schemeSpaceMap_iff.2 (IsPullback.of_hasPullback (overHom hS hk σ A)
    (overHom hS hk σ A))).hom_ext ?_ ?_
  · rw [Category.assoc, squareSpaceIso_hom_fst, h₁, ← schemeSpaceMap_comp, pullback.lift_fst]
  · rw [Category.assoc, squareSpaceIso_hom_snd, h₂, ← schemeSpaceMap_comp, pullback.lift_snd]

variable {f g : A ⟶ A} (hf : (BigFppfOver.toScheme B S hS).map f' = f.left)
  (hg : (BigFppfOver.toScheme B S hS).map g' = g.left)

include hf hg in
/-- Morphisms of the site that are given by endomorphisms of `A` over `k` lie over `Spec k`. -/
theorem comp_overHom_eq : f' ≫ overHom hS hk σ A = g' ≫ overHom hS hk σ A := by
  refine (BigFppfOver.toScheme B S hS).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, hf, hg]
  exact (Over.w f).trans (Over.w g).symm

include hf hg in
/-- The morphism of schemes `(f, g) : A ⟶ A ×_k A` underlies the morphism of the site with the
components `f` and `g`. -/
theorem map_lift_comp_squareSchemeIso_hom
    (w : f' ≫ overHom hS hk σ A = g' ≫ overHom hS hk σ A) :
    (BigFppfOver.toScheme B S hS).map (pullback.lift f' g' w) ≫ (squareSchemeIso hS hk σ A).hom =
      (lift f g).left := by
  refine pullback.hom_ext (f := A.hom) (g := A.hom) ?_ ?_
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (squareSchemeIso_hom_fst hS hk σ A)).trans ?_
    rw [← Functor.map_comp, pullback.lift_fst, hf]
    exact (congrArg (fun t ↦ t.left) (lift_fst f g)).symm
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (squareSchemeIso_hom_snd hS hk σ A)).trans ?_
    rw [← Functor.map_comp, pullback.lift_snd, hg]
    exact (congrArg (fun t ↦ t.left) (lift_snd f g)).symm

include hf hg in
/-- The derived inverse image of the complex of an invertible module `M` along the morphism
`(f, g) : A ⟶ A ×_k A`, for `f`, `g` endomorphisms of `A` over `k`, is the complex of the inverse
image of `M`. -/
theorem nonempty_pull_squareModule_iso {j : schemeSpace (overObject hS hk σ A) ⟶
      pullback (schemeSpaceMap (overHom hS hk σ A)) (schemeSpaceMap (overHom hS hk σ A))}
    (h₁ : j ≫ pullback.fst _ _ = schemeSpaceMap f')
    (h₂ : j ≫ pullback.snd _ _ = schemeSpaceMap g')
    (M : SheafOfModules.{u} (structureSheafRing (A ⊗ A).left.toRingedSpace))
    (hM : DCAG.SheafOfModules.IsInvertible (A ⊗ A).left.presheaf
      (A ⊗ A).left.ringCatIsSheaf M) :
    Nonempty ((pull j).obj (squareModule hS hk σ A M) ≅
      representedModuleSingle (overObject hS hk σ A)
        ((modulePullback (lift f g).left.toLRSHom.toShHom).obj M)) :=
  have w := comp_overHom_eq hS hk σ A hf hg
  nonempty_pull_schemeModule_iso _ _ j (pullback.lift f' g' w)
    (comp_squareSpaceIso_hom hS hk σ A w h₁ h₂)
    (map_lift_comp_squareSchemeIso_hom hS hk σ A hf hg w) M hM

end Lift

end DCAG.Examples
