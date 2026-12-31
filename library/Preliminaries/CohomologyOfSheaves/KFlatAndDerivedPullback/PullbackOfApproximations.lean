/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/KFlatAndDerivedPullback/PullbackOfApproximations.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Preliminaries.CohomologyOfSheaves.KFlat.OnARingedSpace
public import Preliminaries.MoreOnAlgebra.KFlat.Pullback
import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfQuasiIsomorphisms
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
import Preliminaries.ModulesOnSites.FlatTensorShortExact

/-!
# Pullback of approximations between K-flat complexes

A map `α` of complexes is an *approximation in degrees `> m`* when it is an isomorphism on
cohomology in every degree `> m` and surjective on cohomology in degree `m`. Degreewise pullback
along a morphism of ringed spaces carries such a map between K-flat complexes to another one. This
is the step of [Stacks, Tag 09U7] that carries the approximation of [Stacks, Tag 05TC] through the
base change.

The cone `C` of `α` is K-flat with vanishing cohomology in degrees `≥ m`. It has a resolution by a
complex of flat modules that vanishes in degrees `≥ m` ([Stacks, Tag 05T7]), and pullback preserves
the quasi-isomorphism.

## Main definitions

* `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.flatProperty`: flatness as a property of the
  objects of `Mod(𝒪_Y)`.

## Main results

* `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.isLE_Q_modulePullback`: pullback preserves the
  upper bound of the cohomology of a K-flat complex.
* `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.homologyBounds_modulePullback`: pullback
  preserves an approximation between K-flat complexes.

## References

* [Stacks Project, Tag 05T7](https://stacks.math.columbia.edu/tag/05T7)
* [Stacks Project, Tag 05TC](https://stacks.math.columbia.edu/tag/05TC)
* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
* [Stacks Project, Tag 09U7](https://stacks.math.columbia.edu/tag/09U7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry TopologicalSpace ZeroObject

universe v u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry.RingedSpace.KFlatDerivedPullback

/-! ### Flatness as an object property -/

/-- Flatness as a property of the objects of `Mod(𝒪_Y)`. -/
abbrev flatProperty (Y : RingedSpace.{u, u}) : ObjectProperty (Modules Y) :=
  fun M ↦ AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := Y.sheaf) M

/-- The zero module is flat. -/
instance containsZero_flatProperty (Y : RingedSpace.{u, u}) :
    (flatProperty Y).ContainsZero where
  exists_zero := by
    refine ⟨0, isZero_zero _, ?_⟩
    have hz : IsZero ((DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf).flip.obj
        (0 : Modules Y)) :=
      Functor.isZero _ fun G ↦
        Functor.map_isZero ((DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf).obj G)
          (isZero_zero _)
    exact (DCAG.SheafOfModules.FlatCoproduct.isFlat_iff_exactFunctor_sheafTensor.{u, u} Y.sheaf
      (0 : Modules Y)).2
      ⟨⟨fun J _ _ ↦ Functor.preservesLimitsOfShape_of_isZero _ hz J⟩,
        ⟨fun J _ _ ↦ Functor.preservesColimitsOfShape_of_isZero _ hz J⟩⟩

/-- Every `𝒪_Y`-module is a quotient of a flat one. -/
theorem exists_flat_epi (Y : RingedSpace.{u, u}) (M : Modules Y) :
    ∃ (N : Modules Y) (_ : flatProperty Y N) (p : N ⟶ M), Epi p := by
  obtain ⟨N, π, hflat, hepi⟩ :=
    DCAG.SheafOfModules.FlatTensorShortExact.exists_epi_from_flat Y.sheaf M
  exact ⟨N, hflat, π, hepi⟩

/-! ### Degreewise pullback preserves an approximation -/

/-- Let `f : X ⟶ Y` be a morphism of ringed spaces and `C` a K-flat complex of `𝒪_Y`-modules without
cohomology in degrees `> n`. Then `f^*C` has no cohomology in degrees `> n`. -/
theorem isLE_Q_modulePullback {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (C : CochainComplex (Modules Y) ℤ) (hC : KFlat Y C) (n : ℤ)
    [hn : (DerivedCategory.Q.obj C).IsLE n] :
    (DerivedCategory.Q.obj (((DCAG.KFlat.modulePullback f).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj C)).IsLE n := by
  have : C.IsLE n := (DerivedCategory.isLE_Q_obj_iff _ _).1 hn
  obtain ⟨F, s, hs, hFflat, hFLE⟩ :=
    (CochainComplex.exists_quasiIso_prop (flatProperty Y) (exists_flat_epi Y) n).2 C
  have : CochainComplex.IsStrictlyLE (((DCAG.KFlat.modulePullback f).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj F) n := by
    rw [CochainComplex.isStrictlyLE_iff]
    exact fun i hi ↦ Functor.map_isZero _ (F.isZero_of_isStrictlyLE n i hi)
  have : IsIso (DerivedCategory.Q.map
      (((DCAG.KFlat.modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map s)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 (quasiIso_modulePullback_of_kFlat f s hs
      (kFlat_of_boundedAbove_of_flat Y F ⟨n, hFLE⟩ hFflat) hC)
  exact DerivedCategory.TStructure.t.isLE_of_iso
    (asIso (DerivedCategory.Q.map (((DCAG.KFlat.modulePullback f).mapHomologicalComplex
      (ComplexShape.up ℤ)).map s))) n

/-- Let `f : X ⟶ Y` be a morphism of ringed spaces and `α : R ⟶ P` a map of K-flat complexes of
`𝒪_Y`-modules that is an isomorphism on cohomology in degrees `> m` and surjective on cohomology in
degree `m`. Then `f^*α` has the same two properties. -/
theorem homologyBounds_modulePullback {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    {R P : CochainComplex (Modules Y) ℤ} (α : R ⟶ P) (m : ℤ) (hR : KFlat Y R) (hP : KFlat Y P)
    (hiso : ∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap α j))
    (hepi : Epi (HomologicalComplex.homologyMap α m)) :
    (∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap
        (((DCAG.KFlat.modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map α)
        j)) ∧
      Epi (HomologicalComplex.homologyMap
        (((DCAG.KFlat.modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map α)
        m) := by
  have : (DerivedCategory.Q.obj (CochainComplex.mappingCone α)).IsLE (m - 1) :=
    DerivedCategory.triangle_obj₃_isLE_of_approximation
      (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle α))
      (DerivedCategory.mappingCone_triangle_distinguished α) m
      (fun i hi ↦ (DerivedCategory.isIso_homologyFunctor_map_Q_map_iff α i).2 (hiso i hi))
      ((DerivedCategory.epi_homologyFunctor_map_Q_map_iff α m).2 hepi)
  have := isLE_Q_modulePullback f _ (kFlat_mappingCone Y α hR hP) (m - 1)
  obtain ⟨h₁, h₂⟩ := DerivedCategory.approximation_of_triangle_isLE
    (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle
      (((DCAG.KFlat.modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map α)))
    (DerivedCategory.mappingCone_triangle_distinguished _) m
    (DerivedCategory.TStructure.t.isLE_of_iso (DerivedCategory.Q.mapIso
      (CochainComplex.mappingCone.mapHomologicalComplexIso α (DCAG.KFlat.modulePullback f)))
      (m - 1))
  exact ⟨fun j hj ↦ (DerivedCategory.isIso_homologyFunctor_map_Q_map_iff _ j).1 (h₁ j hj),
    (DerivedCategory.epi_homologyFunctor_map_Q_map_iff _ m).1 h₂⟩

end AlgebraicGeometry.RingedSpace.KFlatDerivedPullback

end
