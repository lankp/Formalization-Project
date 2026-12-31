/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleAffineBijective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSectionsComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAffineComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModule
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison
public import SchemeTheory.TopologiesOnSchemes.AssociatedModuleAffineBaseChange

/-!
# Morphisms which are bijective on affine étale charts

A morphism of sheaves of modules on the small étale site of an algebraic space is an isomorphism if
it is bijective on the sections over affine étale charts. A morphism of presheaves of abelian groups
with this property becomes an isomorphism after sheafification.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.isIso_of_bijective_app_of_isAffineChart`: the case of sheaves
  of modules.
* `AlgebraicGeometry.Space.SmallEtale.isIso_presheafToSheaf_map_of_bijective_app_of_isAffineChart`:
  the case of presheaves of abelian groups.

## References

* [Stacks Project, Tag 04JS](https://stacks.math.columbia.edu/tag/04JS)
-/

public section

open CategoryTheory Opposite

universe m u

namespace AlgebraicGeometry.Space.SmallEtale

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

include hF in
/-- A morphism of sheaves of modules which is surjective on the sections over affine étale charts is
locally surjective. -/
theorem isLocallySurjective_of_surjective_app_of_isAffineChart
    {M N : SheafOfModules.{m} (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F
        hF).O)}
    (φ : M ⟶ N)
    (h : ∀ Z : SmallEtale B S hS F, IsAffine (chartScheme Z) →
      Function.Surjective (φ.val.app (op Z)).hom) :
    PresheafOfModules.IsLocallySurjective (smallEtaleRingedSite B S hS F hF).J φ.val := by
  constructor
  intro Z s
  refine (topology B S hS F).superset_covering ?_
    ((isCoverDense_affineEtaleInclusion B S hS F hF).is_cover Z)
  rintro W g ⟨⟨A, lift, map, fac⟩⟩
  obtain ⟨t, ht⟩ := h ((AffineEtale.inclusion B S hS F).obj A) A.property
    (((PresheafOfModules.toPresheaf _).obj N.val).map map.op s)
  have hm : (Presheaf.imageSieve ((PresheafOfModules.toPresheaf _).map φ.val) s).arrows map :=
    ⟨t, ht⟩
  have hgl := (Presheaf.imageSieve ((PresheafOfModules.toPresheaf _).map φ.val)
    s).downward_closed hm lift
  rw [← fac]
  exact hgl

include hF in
/-- A morphism of sheaves of modules which is injective on the sections over affine étale charts is
locally injective. -/
theorem isLocallyInjective_of_injective_app_of_isAffineChart
    {M N : SheafOfModules.{m} (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F
        hF).O)}
    (φ : M ⟶ N)
    (h : ∀ Z : SmallEtale B S hS F, IsAffine (chartScheme Z) →
      Function.Injective (φ.val.app (op Z)).hom) :
    PresheafOfModules.IsLocallyInjective (smallEtaleRingedSite B S hS F hF).J φ.val := by
  constructor
  intro Z x y hxy
  refine (topology B S hS F).superset_covering ?_
    ((isCoverDense_affineEtaleInclusion B S hS F hF).is_cover Z.unop)
  rintro W g ⟨⟨A, lift, map, fac⟩⟩
  have hm : (Presheaf.equalizerSieve
      (F := (PresheafOfModules.toPresheaf _).obj M.val) x y).arrows map := by
    refine h ((AffineEtale.inclusion B S hS F).obj A) A.property ?_
    have hx := NatTrans.naturality_apply
      ((PresheafOfModules.toPresheaf _).map φ.val) map.op x
    have hy := NatTrans.naturality_apply
      ((PresheafOfModules.toPresheaf _).map φ.val) map.op y
    exact hx.trans ((congrArg (fun z ↦ ((PresheafOfModules.toPresheaf _).obj N.val).map map.op z)
      hxy).trans hy.symm)
  have hgl := (Presheaf.equalizerSieve
      (F := (PresheafOfModules.toPresheaf _).obj M.val) x y).downward_closed hm lift
  rw [← fac]
  exact hgl

include hF in
/-- A morphism of sheaves of modules which is bijective on the sections over affine étale charts is
an isomorphism. -/
theorem isIso_of_bijective_app_of_isAffineChart
    {M N : SheafOfModules.{m} (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F
        hF).O)}
    (φ : M ⟶ N)
    (h : ∀ Z : SmallEtale B S hS F, IsAffine (chartScheme Z) →
      Function.Bijective (φ.val.app (op Z)).hom) :
    IsIso φ :=
  have := isLocallyInjective_of_injective_app_of_isAffineChart B S hS F hF φ
    fun Z hZ ↦ (h Z hZ).1
  have := isLocallySurjective_of_surjective_app_of_isAffineChart B S hS F hF φ
    fun Z hZ ↦ (h Z hZ).2
  DCAG.SheafOfModules.isIso_of_isLocallyBijective φ

/-! ### Presheaves of abelian groups -/

section Presheaf

variable {P Q : (SmallEtale B S hS F)ᵒᵖ ⥤ AddCommGrpCat.{m}} (α : P ⟶ Q)

include hF in
/-- A morphism of presheaves of abelian groups which is surjective on the sections over affine étale
charts is locally surjective. -/
theorem isLocallySurjective_presheaf_of_surjective_app_of_isAffineChart
    (h : ∀ Z : SmallEtale B S hS F, IsAffine (chartScheme Z) →
      Function.Surjective (α.app (op Z))) :
    Presheaf.IsLocallySurjective (topology B S hS F) α := by
  constructor
  intro Z s
  refine (topology B S hS F).superset_covering ?_
    ((isCoverDense_affineEtaleInclusion B S hS F hF).is_cover Z)
  rintro W g ⟨⟨A, lift, map, fac⟩⟩
  obtain ⟨t, ht⟩ := h ((AffineEtale.inclusion B S hS F).obj A) A.property (Q.map map.op s)
  rw [← fac]
  exact (Presheaf.imageSieve α s).downward_closed (f := map) ⟨t, ht⟩ lift

include hF in
/-- A morphism of presheaves of abelian groups which is injective on the sections over affine étale
charts is locally injective. -/
theorem isLocallyInjective_presheaf_of_injective_app_of_isAffineChart
    (h : ∀ Z : SmallEtale B S hS F, IsAffine (chartScheme Z) →
      Function.Injective (α.app (op Z))) :
    Presheaf.IsLocallyInjective (topology B S hS F) α := by
  constructor
  intro Z x y hxy
  refine (topology B S hS F).superset_covering ?_
    ((isCoverDense_affineEtaleInclusion B S hS F hF).is_cover Z.unop)
  rintro W g ⟨⟨A, lift, map, fac⟩⟩
  have hm : (Presheaf.equalizerSieve (F := P) x y).arrows map :=
    h ((AffineEtale.inclusion B S hS F).obj A) A.property <|
      (NatTrans.naturality_apply α map.op x).trans
        ((congrArg (fun z ↦ Q.map map.op z) hxy).trans (NatTrans.naturality_apply α map.op y).symm)
  rw [← fac]
  exact (Presheaf.equalizerSieve (F := P) x y).downward_closed hm lift

include hF in
/-- A morphism of presheaves of abelian groups which is bijective on the sections over affine étale
charts becomes an isomorphism after sheafification. -/
theorem isIso_presheafToSheaf_map_of_bijective_app_of_isAffineChart
    [HasSheafify (topology B S hS F) AddCommGrpCat.{m}]
    [(topology B S hS F).WEqualsLocallyBijective AddCommGrpCat.{m}]
    (h : ∀ Z : SmallEtale B S hS F, IsAffine (chartScheme Z) →
      Function.Bijective (α.app (op Z))) :
    IsIso ((presheafToSheaf (topology B S hS F) AddCommGrpCat.{m}).map α) := by
  have := isLocallyInjective_presheaf_of_injective_app_of_isAffineChart B S hS F hF α
    fun Z hZ ↦ (h Z hZ).1
  have := isLocallySurjective_presheaf_of_surjective_app_of_isAffineChart B S hS F hF α
    fun Z hZ ↦ (h Z hZ).2
  exact (GrothendieckTopology.W_iff _ α).1
    ((GrothendieckTopology.W_iff_isLocallyBijective _ α).2 ⟨inferInstance, inferInstance⟩)

end Presheaf

end AlgebraicGeometry.Space.SmallEtale
