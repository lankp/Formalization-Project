/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/FibredCategory/DerivedLowerShriekDeltaFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Point.Presheaf
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Basic
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.Pullback
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.ModulesOnSites.RingedTopos
public import Preliminaries.ModulesOnSites.RingedSite
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Preliminaries.MoreOnAlgebra.CyclesShortComplex
public import Preliminaries.DerivedCategories.HomotopyCategory.Adjunction
public import Preliminaries.Hypercoverings.Sites.CechNerveHomology
public import Preliminaries.CohomologyOnSites.DerivedPushforward.Existence
public import Preliminaries.CohomologyOnSites.LowerShriek.DerivedExistence
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Preliminaries.DerivedCategories.Functor

/-!
# The homology of derived lower shriek as a homological δ-functor

Let `p : C ⥤ D` be a fibred category over the underlying site of a ringed site, and let
`Lπ_! : D(Ab(C)) ⥤ D(Ab(D))` be the left derived lower-shriek functor of the induced morphism of
topoi. The family `F ↦ H^{-n}(Lπ_! F)`, `n ≥ 0`, is a homological δ-functor: a short exact
sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of abelian sheaves on `C` gives the distinguished triangle
`F₁[0] ⟶ F₂[0] ⟶ F₃[0] ⟶ F₁[1]` of `D(Ab(C))`, its image under `Lπ_!` is distinguished, and the
connecting morphisms are those of the long exact homology sequence of that image.

## Main results

* `DCAG.Sites.FibredCategory.isGE_mapDerivedCategory_obj`: the functor induced on derived
  categories by an exact functor of abelian categories preserves boundedness below.

## References

* [Stacks Project, Tag 08PJ](https://stacks.math.columbia.edu/tag/08PJ)
* [Stacks Project, Tag 08P8](https://stacks.math.columbia.edu/tag/08P8)
* [Stacks Project, Tag 07AC](https://stacks.math.columbia.edu/tag/07AC)
* [Stacks Project, Tag 0150](https://stacks.math.columbia.edu/tag/0150)
* [Stacks Project, Tag 0151](https://stacks.math.columbia.edu/tag/0151)
* [Stacks Project, Tag 05SR](https://stacks.math.columbia.edu/tag/05SR)
* [Stacks Project, Tag 03EW](https://stacks.math.columbia.edu/tag/03EW)
* [Stacks Project, Tag 010T](https://stacks.math.columbia.edu/tag/010T)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated

namespace DCAG.Sites.FibredCategory

universe uD vD uC vC w t v u w₁ w₂ v₁ v₂ u₁ u₂

section MapDerivedCategory

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]

/-- The functor induced on derived categories by an exact functor of abelian categories carries
`D^{≥ n}` into `D^{≥ n}`. -/
theorem isGE_mapDerivedCategory_obj (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (Y : DerivedCategory C₁) (n : ℤ) [Y.IsGE n] :
    (F.mapDerivedCategory.obj Y).IsGE n := by
  obtain ⟨K, _, ⟨e⟩⟩ := Y.exists_iso_Q_obj_of_isGE n
  have hstr : CochainComplex.IsStrictlyGE
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) n := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi ↦ F.map_isZero (K.isZero_of_isStrictlyGE n i hi)
  have e₂ : DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅
      F.mapDerivedCategory.obj Y :=
    (F.mapDerivedCategoryFactors.app K).symm ≪≫ F.mapDerivedCategory.mapIso e.symm
  exact DerivedCategory.TStructure.t.isGE_of_iso e₂ n

end MapDerivedCategory

end DCAG.Sites.FibredCategory

end
