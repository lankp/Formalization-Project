/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/KFlatResolvingDatum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.PullbackPushforwardAdjunction
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.KInjective.Enlargement
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove

/-!
# K-flat resolutions on a ringed space

Let `(Y, O_Y)` be a ringed space. Every complex of `O_Y`-modules admits a quasi-isomorphism from a
K-flat complex with flat terms. The derived pullback along a morphism is computed by such
resolutions.

## Main definitions

* `DCAG.Cohomology.KFlatDerivedPullback.KFlatComplex`: K-flatness of a complex of `O_Y`-modules.
* `DCAG.Cohomology.KFlatDerivedPullback.IsKFlat`: the K-flat objects of the homotopy category.

## Main results

* `DCAG.Cohomology.KFlatDerivedPullback.exists_kFlatResolution`: the existence of K-flat
  resolutions.
* `DCAG.Cohomology.KFlatDerivedPullback.hasResolutions_isKFlat`: the K-flat complexes resolve every
  complex.

## References

* [Stacks Project, Tag 06YF](https://stacks.math.columbia.edu/tag/06YF)
* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
-/

@[expose] public section

open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open AlgebraicGeometry CategoryTheory TopologicalSpace
open RingedSpaceModuleAdjunction

namespace DCAG.Cohomology.KFlatDerivedPullback

universe u

noncomputable section

attribute [local instance] HasDerivedCategory.standard

section Space

variable (Y : RingedSpace.{u, u})

attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive

/-- The total complexes `Tot(K₁ ⊗_{O_Y} K₂)` exist. -/
local instance hasMapBifunctorSheafTensor :
    letI : (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf).Additive :=
      DCAG.SheafOfModules.Tensor.sheafTensor_additive.{u, u, u, u, u} Y.sheaf
    letI : ∀ left : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf),
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf).obj left).Additive :=
      DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{u, u, u, u, u} Y.sheaf
    ∀ K₁ K₂ : CochainComplex
        (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} Y.sheaf)) ℤ,
      HomologicalComplex.HasMapBifunctor K₁ K₂
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)
        (ComplexShape.up ℤ) :=
  DCAG.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor.{u, u, u, u, u}
    (J := Opens.grothendieckTopology Y.carrier) Y.sheaf

/-- A complex of `O_Y`-modules is K-flat if its total tensor product with each acyclic complex is
acyclic. -/
def KFlatComplex (K : CochainComplex
    (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} Y.sheaf)) ℤ) : Prop :=
  letI : (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf).Additive :=
    DCAG.SheafOfModules.Tensor.sheafTensor_additive.{u, u, u, u, u} Y.sheaf
  letI : ∀ left : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf),
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf).obj left).Additive :=
    DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{u, u, u, u, u} Y.sheaf
  CochainComplex.KFlatBifunctor.KFlat
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf) K

/-- Every complex of `O_Y`-modules is the target of a quasi-isomorphism from a K-flat complex with
flat terms, and the morphism is an epimorphism in each degree. See [Stacks, Tag 06YF]. -/
@[stacks 06YF]
theorem exists_kFlatResolution
    (G : CochainComplex (SheafOfModules.{u} (structureSheafRing Y)) ℤ) :
    ∃ (K : CochainComplex (SheafOfModules.{u} (structureSheafRing Y)) ℤ) (g : K ⟶ G),
      KFlatComplex Y K ∧
        (∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u}
          (O := Y.sheaf) (K.X i)) ∧ QuasiIso g ∧ (∀ i : ℤ, Epi (g.f i)) :=
  DCAG.SheafOfModules.KFlatResolution.exists_kFlatResolution Y.sheaf G

/-- The K-flat complexes of `O_Y`-modules, as a property of objects of the unbounded homotopy
category. -/
def IsKFlat :
    ObjectProperty
      (HomotopyCategory (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ)) :=
  fun M ↦ KFlatComplex Y M.as

/-- Every complex of `O_Y`-modules is resolved by a K-flat complex. -/
theorem hasResolutions_isKFlat : DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.HasResolutions
  (IsKFlat Y) := by
  intro M
  obtain ⟨N, rfl⟩ := HomotopyCategory.quotient_obj_surjective M
  obtain ⟨K, g, hK, -, hg, -⟩ := exists_kFlatResolution Y N
  refine ⟨(HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K, hK,
    (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map g, ?_⟩
  rw [HomotopyCategory.quotient_map_mem_quasiIso_iff]
  exact hg

end Space

end

end DCAG.Cohomology.KFlatDerivedPullback

end
