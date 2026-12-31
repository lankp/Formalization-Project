/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/RestrictionToSlice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.CohomologyOnSites.KFlat.KFlatComplexesDefinition
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionFinite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
import Preliminaries.CohomologyOnSites.Localization.RestrictionKInjectiveEssentiallySmall
import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
import Preliminaries.ModulesOnSites.ExtensionByZeroTensorEssentiallySmall
import Preliminaries.ModulesOnSites.Localization.FlatRestriction
import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove
import Preliminaries.MoreOnAlgebra.KFlat.Flat
import Preliminaries.Tags.EgaSgaAttribute

/-!
# K-flat resolutions and restriction to a slice site

Let `(C, O)` be a ringed site and `U` an object of `C`.

## Main definitions

* `DCAG.SheafOfModules.KFlatRestriction.restriction`: the restriction of `O`-modules to `C/U`.
* `DCAG.SheafOfModules.KFlatRestriction.restrictionComplex`: the restriction of a complex.

## Main results

* `DCAG.SheafOfModules.KFlatRestriction.kFlat_restriction_of_isColimit`: the restriction of a
  sequential colimit of bounded above complexes with flat terms is K-flat.
* `DCAG.SheafOfModules.KFlatRestriction.exists_kFlatResolution_restriction_forall`: every complex
  has a K-flat resolution with flat terms whose restriction to every slice is K-flat.

## Implementation notes

The sheaves of rings `(ringSheaf O).over U` and `ringSheaf (O.over U)` are equal by `rfl`. The
functor `restriction` has no type ascription, so that the instances for `SheafOfModules.overFunctor`
apply to it.

## References

* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 0E8J](https://stacks.math.columbia.edu/tag/0E8J)
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.SheafOfModules (IsFlat)

namespace DCAG.SheafOfModules.KFlatRestriction

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u}) (U : C)

/-- The restriction of sheaves of `O`-modules to the site localized at `U`. -/
noncomputable abbrev restriction :=
  SheafOfModules.overFunctor.{u} (Tensor.ringSheaf.{u, u, u} R) U

/-- The restriction of complexes of sheaves of `O`-modules to the site localized at `U`. -/
noncomputable abbrev restrictionComplexFunctor :
    CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} R)) ℤ ⥤
      CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} (R.over U))) ℤ :=
  (restriction R U).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The restriction of a complex of sheaves of `O`-modules to the site localized at `U`. -/
noncomputable abbrev restrictionComplex
    (K : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} R)) ℤ) :
    CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} (R.over U))) ℤ :=
  (restrictionComplexFunctor R U).obj K

/-- The restriction of a complex concentrated in degrees `≤ b` is concentrated in degrees `≤ b`. -/
theorem isStrictlyLE_restriction
    (K : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} R)) ℤ)
    (b : ℤ) [K.IsStrictlyLE b] :
    CochainComplex.IsStrictlyLE (restrictionComplex R U K) b :=
  (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi ↦
    (restriction R U).map_isZero (K.isZero_of_isStrictlyLE b i hi)

variable [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

section

variable [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The restriction of a flat sheaf of `O`-modules to the site localized at `U` is flat. -/
theorem isFlat_restriction (F : SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} R))
    (hF : IsFlat.{u, u, u, u} (O := R) F) :
    IsFlat.{u, u, u, u} (O := R.over U) ((restriction R U).obj F) :=
  FlatRestriction.isFlat_over { C := C, J := J, O := R } U F hF

/-- The restriction of a bounded above complex with flat terms is K-flat. -/
theorem kFlat_restriction_of_isStrictlyLE
    (L : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} R)) ℤ)
    (b : ℤ) [L.IsStrictlyLE b] (hflat : ∀ i : ℤ, IsFlat.{u, u, u, u} (O := R) (L.X i)) :
    CochainComplex.KFlatBifunctor.KFlat (Tensor.sheafTensor.{u, u, u, u, u} (R.over U))
      (restrictionComplex R U L) :=
  kFlat_of_boundedAbove_of_flat (R.over U) _ ⟨b, isStrictlyLE_restriction R U L b⟩
    fun q ↦ isFlat_restriction R U _ (hflat q)

/-- Restriction to a slice preserves the colimits indexed by a category in `Type 0`. -/
@[sga "4 IV 11.2.2" "partial"]
lemma preservesColimitsOfSize_zero_restriction :
    PreservesColimitsOfSize.{0, 0} (restriction R U) :=
  have : PreservesColimitsOfSize.{u, u} (restriction R U) :=
    pushforward_preservesColimits (J := J.over U) (K := J) (Over.forget U)
      (𝟙 ((Tensor.ringSheaf.{u, u, u} R).over U))
  preservesColimitsOfSize_shrink _

/-- The restriction to a slice of a sequential colimit of bounded above complexes with flat terms is
K-flat. -/
theorem kFlat_restriction_of_isColimit
    (D : ℕ ⥤ CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} R)) ℤ)
    (c : Cocone D) (hc : IsColimit c) (hLE : ∀ n : ℕ, ∃ b : ℤ, (D.obj n).IsStrictlyLE b)
    (hflat : ∀ (n : ℕ) (i : ℤ), IsFlat.{u, u, u, u} (O := R) ((D.obj n).X i)) :
    CochainComplex.KFlatBifunctor.KFlat (Tensor.sheafTensor.{u, u, u, u, u} (R.over U))
      (restrictionComplex R U c.pt) := by
  have : PreservesColimitsOfShape ℕ (restriction R U) :=
    (preservesColimitsOfSize_zero_restriction R U).preservesColimitsOfShape
  have hp := CochainComplex.KFlat.preservesColimit_mapHomologicalComplex D (restriction R U)
  refine CochainComplex.KFlatBifunctor.kFlat_of_isColimit _
    ((restrictionComplexFunctor R U).mapCocone c) (hp.preserves hc).some
    (KFlatResolution.preservesColimitsOfShape_nat_sheafTensor_obj (R.over U))
    (KFlatResolution.acyclic_of_isColimit_nat (R.over U)) fun n ↦ ?_
  obtain ⟨b, _⟩ := hLE n
  exact kFlat_restriction_of_isStrictlyLE R U (D.obj n) b (hflat n)

end

/-- Every complex `G` of `O`-modules receives a termwise surjective quasi-isomorphism from a K-flat
complex with flat terms whose restriction to every slice `C/V` is K-flat. -/
theorem exists_kFlatResolution_restriction_forall
    [∀ V : C, HasWeakSheafify (J.over V) AddCommGrpCat.{u}]
    [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (G : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} R)) ℤ) :
    ∃ (K : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} R)) ℤ) (f : K ⟶ G),
      CochainComplex.KFlatBifunctor.KFlat (Tensor.sheafTensor.{u, u, u, u, u} R) K ∧
      (∀ i : ℤ, IsFlat.{u, u, u, u} (O := R) (K.X i)) ∧ QuasiIso f ∧ (∀ i : ℤ, Epi (f.f i)) ∧
      ∀ V : C, CochainComplex.KFlatBifunctor.KFlat
        (Tensor.sheafTensor.{u, u, u, u, u} (R.over V)) (restrictionComplex R V K) := by
  obtain ⟨D, f, hLE, hflat, hqis, hepi⟩ := KFlatResolution.exists_resolution_colimit R G
  exact ⟨colimit D, f, KFlatResolution.kFlat_colimit_of_isStrictlyLE_of_isFlat R D hLE hflat,
    KFlatResolution.isFlat_colimit_X R D hflat, hqis, hepi, fun V ↦
      kFlat_restriction_of_isColimit R V D (colimit.cocone D) (colimit.isColimit D) hLE hflat⟩

end DCAG.SheafOfModules.KFlatRestriction

end
