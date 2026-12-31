/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Leray/AbelianSheafSpectralSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Preliminaries.DerivedCategories.CartanEilenbergResolutions.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.PageInfinity
public import Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.Tower
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic

/-!
# Direct and inverse image of sheaves of abelian groups along a continuous map

## Main definitions

* `DCAG.Cohomology.Leray.sectionsFunctor`: the functor `Γ(U, -)` of sections over an open subset.
* `DCAG.Cohomology.Leray.pushforward`, `DCAG.Cohomology.Leray.inverseImage`: the direct image `f_*`
  and the inverse image `f⁻¹`, adjoint by `DCAG.Cohomology.Leray.inverseImagePushforwardAdjunction`.

## Main results

* `DCAG.Cohomology.Leray.pushforward_preservesInjectiveObjects`: the direct image of an injective
  sheaf is injective.
* `DCAG.Cohomology.Leray.rightAcyclic_of_injective`: an injective object is right acyclic for every
  additive functor.

## References

* [Stacks Project, Tag 01F2](https://stacks.math.columbia.edu/tag/01F2)
* [Stacks Project, Tag 01EX](https://stacks.math.columbia.edu/tag/01EX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace DCAG.Cohomology.Leray

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- Sheaves of abelian groups on a topological space. -/
abbrev AbelianSheaf (X : TopCat.{u}) :=
  Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}

/-- The functor `Γ(U, -)` of sections of sheaves of abelian groups over an open subset `U`. -/
noncomputable abbrev sectionsFunctor (X : TopCat.{u}) (U : Opens X) :
    AbelianSheaf X ⥤ AddCommGrpCat.{u} :=
  (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op U)

/-- Taking sections over an open subset is an additive functor. -/
instance sectionsFunctor_additive (X : TopCat.{u}) (U : Opens X) :
    (sectionsFunctor X U).Additive := by
  change (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj _).Additive
  infer_instance

section

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The direct image `f_*` of sheaves of abelian groups: `(f_* F)(V) = F(f⁻¹ V)`. -/
noncomputable abbrev pushforward : AbelianSheaf X ⥤ AbelianSheaf Y :=
  (Opens.map f).sheafPushforwardContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)

/-- The inverse image `f⁻¹` of sheaves of abelian groups, left adjoint to the direct image. -/
noncomputable abbrev inverseImage : AbelianSheaf Y ⥤ AbelianSheaf X :=
  (Opens.map f).sheafPullback AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)

/-- The adjunction of `f⁻¹` and `f_*` for sheaves of abelian groups. -/
noncomputable def inverseImagePushforwardAdjunction : inverseImage f ⊣ pushforward f :=
  (Opens.map f).sheafAdjunctionContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)

/-- The inverse image of sheaves of abelian groups is left exact. -/
instance preservesFiniteLimits_inverseImage : PreservesFiniteLimits (inverseImage f) :=
  Functor.SmallCategories.instPreservesFiniteLimitsSheafSheafPullbackOfRepresentablyFlat ..

/-- The direct image of an injective sheaf of abelian groups is injective. -/
instance pushforward_preservesInjectiveObjects :
    (pushforward f).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (inverseImagePushforwardAdjunction f)

/-- The direct image of sheaves of abelian groups is an additive functor. -/
instance pushforward_additive : (pushforward f).Additive where
  map_add := by intros; rfl

end

/-- An injective object is right acyclic for every additive functor. -/
theorem rightAcyclic_of_injective {A B : Type*} [Category* A] [Category* B] [Abelian A]
    [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] (F : A ⥤ B) [F.Additive]
    [EnoughInjectives A] (I : A) (hI : Injective I) : F.rightAcyclic I := by
  have : ∀ m : ℤ, Injective (((HomotopyCategory.Plus.singleFunctor A 0).obj I).obj.as.X m) := by
    intro m
    exact inferInstanceAs
      (Injective (((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj I).X m))
  change IsIso _
  infer_instance

section FirstQuadrant

variable {C : Type*} [Category* C] [Abelian C]

namespace FirstQuadrantAbutment

variable (E : CohomologicalSpectralSequenceNat C 2)

/-- In a first quadrant `E₂` spectral sequence every differential into `(0, 1)` vanishes on the
second page. -/
instance hasEdgeMonoAt_zero_one : E.HasEdgeMonoAt (0, 1) 2 :=
  CohomologicalSpectralSequenceNat.hasEdgeMonoAt _ _ _

/-- In a first quadrant `E₂` spectral sequence every differential out of `(2, 0)` vanishes on
the second page. -/
instance hasEdgeEpiAt_two_zero : E.HasEdgeEpiAt (2, 0) 2 :=
  CohomologicalSpectralSequenceNat.hasEdgeEpiAt _ _ _

/-- In a first quadrant `E₂` spectral sequence every differential into `(0, 1)` vanishes from
the third page on. -/
instance hasEdgeMonoAtFrom_zero_one : E.HasEdgeMonoAtFrom (0, 1) 3 :=
  CohomologicalSpectralSequenceNat.hasEdgeMonoAtFrom _ _ _

/-- In a first quadrant `E₂` spectral sequence every differential out of `(2, 0)` vanishes from
the third page on. -/
instance hasEdgeEpiAtFrom_two_zero : E.HasEdgeEpiAtFrom (2, 0) 3 :=
  CohomologicalSpectralSequenceNat.hasEdgeEpiAtFrom _ _ _

end FirstQuadrantAbutment

end FirstQuadrant

end DCAG.Cohomology.Leray

end
