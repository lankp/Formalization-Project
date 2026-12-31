/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/BoundedBelowTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; docstrings.
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The derived tensor product with a bounded below object

Let `(C, O)` be a ringed site. If `E` has tor-amplitude in `[a, ∞)` and `W` has no cohomology below
`n`, then `E ⊗^L W` has no cohomology below `a + n`.

## Main results

* `DCAG.SheafOfModules.DerivedTensorProduct.isGE_tensor_of_hasTorAmplitudeGE`
* `DCAG.SheafOfModules.DerivedTensorProduct.isBoundedBelow_tensor_of_hasFiniteTorDimension`

## References

* [Stacks Project, Tag 08FZ](https://stacks.math.columbia.edu/tag/08FZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

universe u d

namespace DCAG.SheafOfModules.DerivedTensorProduct

variable {X : RingedSite.{u, u, u}} [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (RingedSite.Modules.{u, u, u} X)]
  [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ M, ((sheafTensor.{u, u, u, u, u} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u, u, u} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ)]

omit [HasDerivedCategory.{d} (RingedSite.Modules.{u, u, u} X)] in
/-- If `P` has no terms below `a` and `Z` has no terms below `n`, then `P ⊗ Z` has no terms below
`a + n`. -/
theorem isStrictlyGE_mapBifunctor
    (P Z : CochainComplex (RingedSite.Modules.{u, u, u} X) ℤ) (a n : ℤ)
    [CochainComplex.IsStrictlyGE P a] [CochainComplex.IsStrictlyGE Z n] :
    CochainComplex.IsStrictlyGE (HomologicalComplex.mapBifunctor P Z
      (sheafTensor X.O) (ComplexShape.up ℤ)) (a + n) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  refine (IsZero.iff_id_eq_zero _).mpr ?_
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  have hz : IsZero (((sheafTensor X.O).obj (P.X p)).obj (Z.X q)) := by
    by_cases hp : p < a
    · exact ((sheafTensor X.O).map_isZero
        (P.isZero_of_isStrictlyGE a p hp)).obj _
    · exact ((sheafTensor X.O).obj (P.X p)).map_isZero
        (Z.isZero_of_isStrictlyGE n q (by dsimp at hpq; lia))
  exact hz.eq_of_src _ _

/-- If `E` has tor-amplitude in `[a, ∞)` and `W` has no cohomology below `n`, then `E ⊗^L W` has no
cohomology below `a + n`. -/
@[sga "4 XVII 4.1.9" "(i)⇒(ii)"]
theorem isGE_tensor_of_hasTorAmplitudeGE (T : DerivedTensorProduct.{u, u, u, d} X)
    (E W : RingedSite.DerivedModules.{u, u, u, d} X) (a n : ℤ)
    (hE : HasTorAmplitudeGE T E a) (hW : W.IsGE n) :
    ((T.tensor.obj E).obj W).IsGE (a + n) := by
  obtain ⟨P, hPflat, -, hPzero, ⟨eP⟩⟩ :=
    (hasTorAmplitudeGE_iff_exists_kFlatRepresentative T E a).1 hE
  obtain ⟨Z, hZ, ⟨eZ⟩⟩ := W.exists_iso_Q_obj_of_isGE n
  have hPGE : CochainComplex.IsStrictlyGE P a := by
    rw [CochainComplex.isStrictlyGE_iff]; exact hPzero
  have hTot : (DerivedCategory.Q.obj (HomologicalComplex.mapBifunctor P Z
      (sheafTensor X.O) (ComplexShape.up ℤ))).IsGE (a + n) := by
    rw [DerivedCategory.isGE_Q_obj_iff]
    have := isStrictlyGE_mapBifunctor P Z a n
    infer_instance
  refine DerivedCategory.TStructure.t.isGE_of_iso (X := DerivedCategory.Q.obj
    (HomologicalComplex.mapBifunctor P Z
      (sheafTensor X.O) (ComplexShape.up ℤ))) ?_ (a + n)
  exact (T.comparisonLeft P Z hPflat).symm ≪≫
    (T.tensor.mapIso eP).app (DerivedCategory.Q.obj Z) ≪≫
      ((T.tensor.obj E).mapIso eZ).symm

/-- If `E` has finite tor-dimension and `W` is bounded below, then `E ⊗^L W` is bounded below. -/
@[sga "6 I 5.3" "partial"]
theorem isBoundedBelow_tensor_of_hasFiniteTorDimension (T : DerivedTensorProduct.{u, u, u, d} X)
    (E W : RingedSite.DerivedModules.{u, u, u, d} X)
    (hE : HasFiniteTorDimension T E) (hW : DerivedCategoryB.IsBoundedBelow W) :
    DerivedCategoryB.IsBoundedBelow ((T.tensor.obj E).obj W) := by
  obtain ⟨a, b, hab⟩ := hE
  obtain ⟨n, hn⟩ := hW
  have hW' : W.IsGE n := (DerivedCategory.isGE_iff W n).mpr hn
  refine ⟨a + n, fun i hi ↦ (DerivedCategory.isGE_iff _ (a + n)).1 ?_ i hi⟩
  exact isGE_tensor_of_hasTorAmplitudeGE T E W a n
    (hasTorAmplitudeGE_of_hasTorAmplitude T E a b hab) hW'

end DCAG.SheafOfModules.DerivedTensorProduct

end
