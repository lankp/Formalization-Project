/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/IntervalDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.QcohRestrictEquiv.IsoLocality
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.ExtensionByZeroTensorEssentiallySmall
public import Preliminaries.CohomologyOnSites.DerivedTensor.TensorSymmetry
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOfSize
public import Preliminaries.CohomologyOnSites.DerivedTensor.Interface
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.CohomologyOnSites.TensorComplex.Restriction
public import Preliminaries.CohomologyOnSites.TorAmplitude.DistinguishedTriangles
public import Preliminaries.CohomologyOnSites.TorAmplitude.LocallyFiniteTorDimension
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality
public import Preliminaries.SitesAndSheaves.QuasiCompact
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
import Preliminaries.Tags.StacksAttribute

/-!
# Tor amplitude in a fixed interval descends along a covering family

Let `(C, O)` be a ringed site, `T` a derived tensor product on `D(O)` and `T'` a family of
derived tensor products on the slices. If `V : ι → C` is a family of objects covering the final
object of the site and the restriction of an object `E` of `D(O)` to the localization at each
`V i` has Tor amplitude in one and the same interval `[a, b]`, then `E` itself has Tor amplitude
in `[a, b]`. Consequently, when the site has a quasi-compact terminal object, an object of
locally finite Tor dimension has finite Tor dimension.

## Main results

* `DCAG.SheafOfModules.isZero_of_coversTop`: a sheaf of modules whose restrictions to the
  members of a covering family all vanish is zero.
* `DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitude_of_coversTop`: Tor amplitude in a
  fixed interval on the members of a covering family gives it on the object covered.

## References

* [Stacks Project, Tag 08FZ](https://stacks.math.columbia.edu/tag/08FZ)
* [Stacks Project, Tag 03TT](https://stacks.math.columbia.edu/tag/03TT)
* [Stacks Project, Tag 090H](https://stacks.math.columbia.edu/tag/090H)
* [Stacks Project, Tag 0E8K](https://stacks.math.columbia.edu/tag/0E8K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe t u v w c d

namespace DCAG.SheafOfModules

/-- **Vanishing of a sheaf of modules is local on the site.** If `V : ι → C` is a family of
objects covering the final object of the site and the restriction of `M` to the slice over each
`V i` is zero, then `M` is zero. -/
theorem isZero_of_coversTop {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} {ι : Type t} {V : ι → C} (hV : J.CoversTop V)
    (M : _root_.SheafOfModules.{w} R) (h : ∀ i, IsZero (M.over (V i))) : IsZero M := by
  have hiso : IsIso (0 : M ⟶ M) := by
    refine DCAG.AlgebraicGeometry.QcohRestrictEquiv.isIso_of_isIso_over hV _ fun i => ?_
    have hz : (0 : M ⟶ M).over (V i) = 0 := Functor.map_zero _ _ _
    rw [hz, (h i).eq_of_src 0 (𝟙 _)]
    infer_instance
  rw [IsZero.iff_id_eq_zero]
  have h0 : 𝟙 M = (0 : M ⟶ M) ≫ inv (0 : M ⟶ M) := (IsIso.hom_inv_id _).symm
  rw [zero_comp] at h0
  exact h0

end DCAG.SheafOfModules

end
