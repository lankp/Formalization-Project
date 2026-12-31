/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedImmersionEuler/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Presheaf.MonoidalClosed
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import Preliminaries.CommutativeAlgebra.Ideal.GoingUpGoingDown.Defs
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCohomology.OverField
public import SchemeTheory.CohomologyOfSchemes.ClosedPushforward.Coherent
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormula.Basic
public import SchemeTheory.Varieties.ComponentDegrees.Rank

/-!
# The Euler characteristic of the direct image along a closed immersion

Let `i : Z ⟶ X` be a closed immersion of schemes over a field `k` and `𝒢` a module on `Z`.

## Main results

* `AlgebraicGeometry.finrank_cohomologyOverField_pushforward_of_isClosedImmersion`: `Hⁿ(Z, 𝒢)` and
  `Hⁿ(X, i_* 𝒢)` have the same dimension.
* `AlgebraicGeometry.eulerCharacteristic_pushforward_of_isClosedImmersion`: `χ(X, i_* 𝒢) = χ(Z, 𝒢)`.
* `AlgebraicGeometry.isFiniteLocallyFreeOfRank_pullback`: the inverse image of a finite locally free
  module of constant rank is finite locally free of this rank.
* `AlgebraicGeometry.eulerCharacteristic_tensorSheaf_pushforward_of_isClosedImmersion`: `χ(X, i_* 𝒢
  ⊗ ℰ) = χ(Z, 𝒢 ⊗ i^* ℰ)`.

## References

* [Stacks Project, Tag 089W](https://stacks.math.columbia.edu/tag/089W)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The inverse image of a finite locally free module of constant rank along a morphism of schemes
is finite locally free of the same rank. -/
theorem isFiniteLocallyFreeOfRank_pullback {Y X : Scheme.{u}} (g : Y ⟶ X) (E : X.Modules)
    (r : ℕ) [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E r] :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback g).obj E) r :=
  have : (SheafOfModules.pushforward.{u} g.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction g).isRightAdjoint
  DCAG.AlgebraicGeometry.ComponentDegrees.rankPullbackData g.base g.toRingCatSheafHom E r
    inferInstance

variable (k : Type u) [Field k] {Z X : Scheme.{u}} (i : Z ⟶ X) (f : X ⟶ Spec (.of k))

/-- The vector spaces `Hⁿ(X, i_* 𝒢)` and `Hⁿ(Z, 𝒢)` have the same dimension. -/
theorem finrank_cohomologyOverField_pushforward_of_isClosedImmersion [IsClosedImmersion i]
    (G : Z.Modules) (n : ℕ) :
    Module.finrank k (cohomologyOverField k (i ≫ f) G n) =
      Module.finrank k
        (cohomologyOverField k f ((Scheme.Modules.pushforward i).obj G) n) :=
  (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k i f G n).toLinearEquiv.finrank_eq

/-- The Euler characteristic of the direct image along a closed immersion: `χ(X, i_* 𝒢) = χ(Z, 𝒢)`.
-/
theorem eulerCharacteristic_pushforward_of_isClosedImmersion [IsClosedImmersion i] [IsProper f]
    (G : Z.Modules) (hG : SheafOfModules.IsCoherent G)
    (hpush : SheafOfModules.IsCoherent ((Scheme.Modules.pushforward i).obj G)) :
    @eulerCharacteristic k _ X f _ ((Scheme.Modules.pushforward i).obj G) hpush =
      @eulerCharacteristic k _ Z (i ≫ f) _ G hG := by
  rw [eulerCharacteristic_eq_finsum, eulerCharacteristic_eq_finsum]
  exact finsum_congr fun n => by
    rw [finrank_cohomologyOverField_pushforward_of_isClosedImmersion k i f G n]

/-- The Euler characteristic of the tensor product with a direct image along a closed immersion:
`χ(X, i_* 𝒢 ⊗ ℰ) = χ(Z, 𝒢 ⊗ i^* ℰ)`. -/
@[sga "6 X 4.4" "(4.4.2), special case"]
theorem eulerCharacteristic_tensorSheaf_pushforward_of_isClosedImmersion [IsClosedImmersion i]
    [IsProper f] [IsLocallyNoetherian X] (G : Z.Modules) (E : X.Modules)
    (hG : SheafOfModules.IsCoherent G) (hE : SheafOfModules.IsCoherent E)
    (hpushG : SheafOfModules.IsCoherent ((Scheme.Modules.pushforward i).obj G))
    (hpullE : SheafOfModules.IsCoherent ((Scheme.Modules.pullback i).obj E)) :
    @eulerCharacteristic k _ X f _
        ((((DCAG.SheafOfModules.Tensor.sheafTensor
            ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj
              (((Scheme.Modules.pushforward i).obj G))).obj (E)))
        (@SheafOfModules.tensorSheaf_isCoherent X.toRingedSpace _ E hpushG hE) =
      @eulerCharacteristic k _ Z (i ≫ f) _
        ((((DCAG.SheafOfModules.Tensor.sheafTensor
            ⟨((Z.toRingedSpace)).presheaf, ((Z.toRingedSpace)).IsSheaf⟩).obj
              (G)).obj (((Scheme.Modules.pullback i).obj E))))
        (@SheafOfModules.tensorSheaf_isCoherent Z.toRingedSpace G _ hG hpullE) := by
  have hT := @SheafOfModules.tensorSheaf_isCoherent Z.toRingedSpace G _ hG hpullE
  have hZ := @isCoherent_pushforward_of_isClosedImmersion Z X i _ _ _ hT
  refine Eq.trans ?_ (eulerCharacteristic_pushforward_of_isClosedImmersion k i f _ hT hZ)
  exact @eulerCharacteristic_eq_of_iso k _ X f _ _ _
    (@SheafOfModules.tensorSheaf_isCoherent X.toRingedSpace _ E hpushG hE) hZ
    (DCAG.AffineProjectionFormula.closedImmersionProjectionFormulaIso i G E)

end AlgebraicGeometry

end
