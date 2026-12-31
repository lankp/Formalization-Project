/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/PerfectDerivedPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfQuasiIsomorphisms
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.RestrictionIsPullback
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.MoreOnAlgebra.KFlat.Iso
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModuleFunctors
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkModulePullback
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
import Preliminaries.Categories.Functor.NatIsoMonoEpi
import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.DerivedPullbackOfKFlat
import Preliminaries.CohomologyOfSheaves.PerfectComplexes.MappingCone
import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
import SchemeTheory.MorphismsOfSchemes.Support.FiniteType

/-!
# The derived pullback of a perfect object is perfect

Let `f : X ⟶ Y` be a morphism of ringed spaces and `E` a perfect object of `D(𝒪_Y)`. A K-flat
complex represents `E`, and its pullback represents `Lf^* E` and is locally quasi-isomorphic to the
pullback of a strictly perfect complex.

## Main definitions

* `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.hasDerivedCategoryOXModOfStructureSheafRing`:
  a derived category of modules over `structureSheafRing X` is one for `StrictlyPerfect.OXMod X`.

## Main results

* `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.isPerfectComplex_modulePullback`: the pullback
  of a perfect K-flat complex is perfect.
* `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.isPerfect_derivedPullback`: the derived
  pullback of a perfect object is perfect.

## References

* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
* [Stacks Project, Tag 09U6](https://stacks.math.columbia.edu/tag/09U6)
* [Stacks Project, Tag 09U7](https://stacks.math.columbia.edu/tag/09U7)
* [Stacks Project, Tag 09UA](https://stacks.math.columbia.edu/tag/09UA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open StrictlyPerfect RingedSpaceModuleAdjunction DCAG.Cohomology.HigherDirectImage

namespace AlgebraicGeometry.RingedSpace.KFlatDerivedPullback

universe u d d' w₁ w₂

/-- A quasi-isomorphism followed by an isomorphism is a quasi-isomorphism. -/
theorem quasiIso_comp_isIso {A : Type*} [Category A] [Abelian A]
    {K L M : CochainComplex A ℤ} (g : K ⟶ L) (h : L ⟶ M) (hg : QuasiIso g) (hh : IsIso h) :
    QuasiIso (g ≫ h) := by
  have := hg
  have := hh
  infer_instance

/-- The pullback of a perfect K-flat complex along a morphism of ringed spaces is perfect. -/
theorem isPerfectComplex_modulePullback {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (P : CochainComplex (Modules Y) ℤ) (hPk : KFlat Y P)
    (hP : DCAG.Cohomology.PerfectComplexes.IsPerfectComplex (X := Y) P) :
    DCAG.Cohomology.PerfectComplexes.IsPerfectComplex (X := X)
      (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) := by
  obtain ⟨I, V, hcover, hV⟩ :=
    (DCAG.Cohomology.PerfectComplexes.isPerfectComplex_iff (X := Y) P).mp hP
  refine (DCAG.Cohomology.PerfectComplexes.isPerfectComplex_iff (X := X) _).mpr
    ⟨I, fun i ↦ preimageOpen f (V i), ?_, fun i ↦ ?_⟩
  · apply top_unique
    intro x _
    have hfx : f.hom.base x ∈ iSup V := by rw [hcover]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hfx
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  · obtain ⟨Q, hQ, α, hα⟩ := hV i
    have h1 : QuasiIso
        (((modulePullback (restrictedMorphism f (V i))).mapHomologicalComplex
          (ComplexShape.up ℤ)).map α) :=
      quasiIso_modulePullback_of_kFlat (restrictedMorphism f (V i)) α hα
        (kFlat_of_isStrictlyPerfect Q hQ) (kFlat_restrictComplex (V i) P hPk)
    exact ⟨((modulePullback (restrictedMorphism f (V i))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Q,
      StrictlyPerfect.isStrictlyPerfect_modulePullback
        (restrictedMorphism f (V i)) Q hQ,
      ((modulePullback (restrictedMorphism f (V i))).mapHomologicalComplex
        (ComplexShape.up ℤ)).map α ≫ (restrictComplexPullbackIso f (V i) P).inv,
      quasiIso_comp_isIso _ _ h1 (Iso.isIso_inv (restrictComplexPullbackIso f (V i) P))⟩

/-- A derived category of modules over `structureSheafRing X` is one for `StrictlyPerfect.OXMod X`.
The two categories agree only by unfolding, so this is made an instance where both occur. -/
@[instance_reducible] def hasDerivedCategoryOXModOfStructureSheafRing (X : RingedSpace.{u, u})
    [HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X))] :
    HasDerivedCategory.{w₁} (OXMod.{u, u} X) :=
  inferInstanceAs (HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X)))

attribute [local instance] hasDerivedCategoryOXModOfStructureSheafRing in
/-- The derived pullback along a morphism `f : X ⟶ Y` of a perfect object of `D(𝒪_Y)` is a perfect
object of `D(𝒪_X)`. -/
@[stacks 09UA]
theorem isPerfect_derivedPullback {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    [hX : HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X))]
    [hY : HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheafRing Y))]
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)))
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := Y) E) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X)
      ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).obj E) := by
  obtain ⟨K, hK, ⟨eKE⟩⟩ := hE
  obtain ⟨P, p, hPk, -, hp, -⟩ := exists_kFlatResolution Y K
  have : IsIso ((DerivedCategory.Q (C := SheafOfModules.{u} (structureSheafRing Y))).map p) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := SheafOfModules.{u} (structureSheafRing Y))
      p).2 hp
  have e : (DerivedCategory.Q (C := SheafOfModules.{u} (structureSheafRing X))).obj
      (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≅
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).obj E :=
    (DCAG.Cohomology.derivedPullbackIsoPullbackOfKFlat f P hPk).symm ≪≫
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).mapIso
        (asIso ((DerivedCategory.Q (C := SheafOfModules.{u} (structureSheafRing Y))).map p) ≪≫
          eKE)
  exact ⟨_, isPerfectComplex_modulePullback f P hPk
    ((AlgebraicGeometry.RingedSpace.isPerfectComplex_iff_of_quasiIso (X := Y) p hp).2 hK), ⟨e⟩⟩

end AlgebraicGeometry.RingedSpace.KFlatDerivedPullback

end
