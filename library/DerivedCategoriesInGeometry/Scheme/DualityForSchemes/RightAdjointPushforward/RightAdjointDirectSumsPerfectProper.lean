/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointPushforward/
RightAdjointDirectSumsPerfectProper.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CompactPerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.PerfectMorphism.PerfectDirectImageLocallySmall
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentPushforwardLocallySmall
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.PullbackComparisonGeneral
public import Preliminaries.DerivedCategories.RightAdjointCoproductsFamily

/-!
# Right adjoints of direct images commute with direct sums

Let `f : X ⟶ Y` be a morphism of schemes with `X` quasi-compact and quasi-separated.  If
`Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` preserves compact objects, then its right adjoints commute with
direct sums.  This holds for `f` perfect and proper between Noetherian schemes, so the twisted
inverse image `f^×` commutes with direct sums.

## Main results

* `DCAG.Duality.preservesColimitsOfShape_rightAdjoint_of_isCompactObject_map`: a right adjoint of
  `Rf_*` commutes with direct sums if `Rf_*` preserves compact objects.
* `DCAG.Duality.isCompactObject_quasiCoherentDerivedPushforward`: `Rf_*` preserves compact objects
  for `f` perfect and proper between Noetherian schemes.
* `DCAG.Duality.preservesColimitsOfShape_rightAdjoint_quasiCoherentDerivedPushforward`: a right
  adjoint of `Rf_*` commutes with direct sums for such `f`.
* `DCAG.Duality.preservesColimitsOfShape_twistedInverseImage`: `f^×` commutes with direct sums for
  such `f`.

## References

* [Stacks Project, Tag 09M1](https://stacks.math.columbia.edu/tag/09M1)
* [Stacks Project, Tag 0A9R](https://stacks.math.columbia.edu/tag/0A9R)
* [Stacks Project, Tag 0B6G](https://stacks.math.columbia.edu/tag/0B6G)
-/

-- The derived categories in the locally small models, which are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open DCAG.Duality.DerivedPushforward

universe u

namespace DCAG.Duality

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  (hpush : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward f).obj K.obj)).IsQuasicoherent)

/-- **A right adjoint of `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` commutes with direct sums if `Rf_*`
preserves compact objects**, for `X` quasi-compact and quasi-separated. -/
theorem preservesColimitsOfShape_rightAdjoint_of_isCompactObject_map [CompactSpace X]
    [QuasiSeparatedSpace X] {a : quasiCoherentDerivedCategory Y ⥤ quasiCoherentDerivedCategory X}
    (adj : quasiCoherentDerivedPushforward f hpush ⊣ a)
    (hcomp : ∀ E : quasiCoherentDerivedCategory X, IsCompactObject.{u} E →
      IsCompactObject.{u} ((quasiCoherentDerivedPushforward f hpush).obj E))
    (J : Type u) : PreservesColimitsOfShape (Discrete J) a := by
  obtain ⟨ι, E, hEc, hE⟩ := QcqsGeneration.isCompactlyGenerated_quasiCoherentDerivedCategory X
  have hsumX := hasCoproducts_quasiCoherentDerivedCategory X
  have hsumY := hasCoproducts_quasiCoherentDerivedCategory Y
  have hadd : a.Additive := adj.right_adjoint_additive
  exact Pretriangulated.preservesColimitsOfShape_discrete_of_isCompactObject_map_ofObj adj E hE
    hEc (fun i ↦ hcomp _ (hEc i)) J

/-- The direct image `Rf_*E` of a compact object `E` of `D_QCoh(𝒪_X)` along a perfect proper
morphism of Noetherian schemes is perfect.  See also [Stacks, Tag 0B6G]. -/
theorem isPerfect_quasiCoherentDerivedPushforward_of_isCompactObject [IsNoetherian X]
    [IsNoetherian Y] [Perfect f] [IsProper f] (E : quasiCoherentDerivedCategory X)
    (hE : IsCompactObject.{u} E) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect (X := Y.toRingedSpace)
      ((quasiCoherentDerivedPushforward f hpush).obj E).obj :=
  AlgebraicGeometry.PerfectProperDirectImage.isPerfect_derivedPushforward_of_isPerfect_locallySmall
    f E.obj (isPerfect_of_isCompactObject E hE)

/-- **The functor `Rf_*` of a perfect proper morphism of Noetherian schemes preserves compact
objects of `D_QCoh`.** See also [Stacks, Tags 09M1 and 0B6G]. -/
theorem isCompactObject_quasiCoherentDerivedPushforward [IsNoetherian X] [IsNoetherian Y]
    [Perfect f] [IsProper f] (E : quasiCoherentDerivedCategory X) (hE : IsCompactObject.{u} E) :
    IsCompactObject.{u} ((quasiCoherentDerivedPushforward f hpush).obj E) :=
  isCompactObject_of_isPerfect _ (isPerfect_quasiCoherentDerivedPushforward_of_isCompactObject f
    hpush E hE)

/-- **A right adjoint of `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` commutes with direct sums for a perfect
proper morphism of Noetherian schemes** [Stacks, Tag 0A9R]. -/
@[stacks 0A9R]
theorem preservesColimitsOfShape_rightAdjoint_quasiCoherentDerivedPushforward
    [IsNoetherian X] [IsNoetherian Y] [Perfect f] [IsProper f]
    {a : quasiCoherentDerivedCategory Y ⥤ quasiCoherentDerivedCategory X}
    (adj : quasiCoherentDerivedPushforward f hpush ⊣ a) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) a :=
  preservesColimitsOfShape_rightAdjoint_of_isCompactObject_map f hpush adj
    (isCompactObject_quasiCoherentDerivedPushforward f hpush) J

/-- **The twisted inverse image `f^×` of a perfect proper morphism of Noetherian schemes commutes
with direct sums** [Stacks, Tag 0A9R]. -/
@[stacks 0A9R]
instance preservesColimitsOfShape_twistedInverseImage [IsNoetherian X] [IsNoetherian Y]
    [Perfect f] [IsProper f] (J : Type u) :
    PreservesColimitsOfShape (Discrete J)
      (twistedInverseImage f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)) :=
  preservesColimitsOfShape_rightAdjoint_quasiCoherentDerivedPushforward f _
    (twistedInverseImageAdjunction f _) J

end DCAG.Duality

end
