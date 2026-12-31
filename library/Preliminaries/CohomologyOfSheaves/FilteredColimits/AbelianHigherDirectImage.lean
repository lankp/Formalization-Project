/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/FilteredColimits/AbelianHigherDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
import Preliminaries.SitesAndSheaves.LocallyBijective
import Preliminaries.CohomologyOnSites.HigherDirectImage.SheafifiedCohomologyPresheaf
import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.Abelian
import Preliminaries.CohomologyOfSheaves.MayerVietorisAndLimits.BasisOfOpens
import Preliminaries.CohomologyOnSites.HigherDirectImage.FilteredColimits
import Preliminaries.Tags.StacksAttribute

/-!
# Higher direct images of abelian sheaves and colimits

Let `f : X ⟶ Y` be a continuous map.

## Main definitions

* `DCAG.Cohomology.AbelianSheaf.sectionsOver`, `cohomologyOver`: the functor `Γ(U, -)` on abelian
  sheaves and its right derived functors `Hᵖ(U, -)`.
* `DCAG.Cohomology.AbelianSheaf.higherDirectImage`: the functors `Rᵖf_*` on abelian sheaves.

## Main results

* `DCAG.Cohomology.AbelianSheaf.preservesColimit_higherDirectImage_of_isBasis`: `Rᵖf_*` commutes
  with a colimit if `Hᵖ(f⁻¹V, -)` does for the members `V` of a basis of `Y`.

## References

* [Stacks Project, Tag 0H7A](https://stacks.math.columbia.edu/tag/0H7A)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u v

namespace DCAG.Cohomology.AbelianSheaf

variable {X Y : TopCat.{u}}
variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{v}]
variable [HasSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{v}]
variable [EnoughInjectives (X.Sheaf AddCommGrpCat.{v})]

/-- The functor `Γ(U, -)` on abelian sheaves.  It is reducible so that the instances for the
evaluation of presheaves apply. -/
noncomputable abbrev sectionsOver (U : Opens X) :
    X.Sheaf AddCommGrpCat.{v} ⥤ AddCommGrpCat.{v} :=
  TopCat.Sheaf.forget AddCommGrpCat.{v} X ⋙
    (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{v}).obj (op U)

/-- The cohomology `Hᵖ(U, -)` of abelian sheaves: the right derived functor of `Γ(U, -)`. -/
noncomputable def cohomologyOver (U : Opens X) (p : ℕ) :
    X.Sheaf AddCommGrpCat.{v} ⥤ AddCommGrpCat.{v} := by
  letI : (sectionsOver U).Additive :=
    { map_add := by
        intros
        change ((TopCat.Sheaf.forget AddCommGrpCat.{v} X).map (_ + _)).app (op U) = _
        rw [Functor.map_add (TopCat.Sheaf.forget AddCommGrpCat.{v} X)]
        rfl }
  exact (sectionsOver U).rightDerived p

/-- The higher direct image `Rᵖf_*` of abelian sheaves. -/
noncomputable def higherDirectImage (f : X ⟶ Y) (p : ℕ) :
    X.Sheaf AddCommGrpCat.{v} ⥤ Y.Sheaf AddCommGrpCat.{v} := by
  letI : (TopCat.Sheaf.pushforward AddCommGrpCat.{v} f).Additive :=
    { map_add := by intros; rfl }
  exact (TopCat.Sheaf.pushforward AddCommGrpCat.{v} f).rightDerived p

/-- If `Hᵖ(f⁻¹V, -)` commutes with a colimit of abelian sheaves for the members `V` of a basis of
`Y`, then so does `Rᵖf_*`. -/
@[stacks 0H7A]
theorem preservesColimit_higherDirectImage_of_isBasis
    {I : Type v} [SmallCategory I] (f : X ⟶ Y)
    (F : I ⥤ X.Sheaf AddCommGrpCat.{v}) (p : ℕ)
    (h : Opens.IsBasis {V : Opens Y |
      PreservesColimit F (cohomologyOver ((Opens.map f).obj V) p)}) :
    PreservesColimit F (higherDirectImage f p) := by
  have : EnoughInjectives (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{v}) :=
    inferInstanceAs (EnoughInjectives (X.Sheaf AddCommGrpCat.{v}))
  refine DCAG.Cohomology.HigherDirectImage.preservesColimit_rightDerived_sheafPushforwardContinuous
    (J := Opens.grothendieckTopology X) (K := Opens.grothendieckTopology Y)
    (u := Opens.map f) (p := p) (F := F) fun V ↦ ?_
  obtain ⟨ι, U, g, hg, hU⟩ := h.hasEnoughObjects V
  exact ⟨⟨ι, U, g⟩, hg, hU⟩

end DCAG.Cohomology.AbelianSheaf
