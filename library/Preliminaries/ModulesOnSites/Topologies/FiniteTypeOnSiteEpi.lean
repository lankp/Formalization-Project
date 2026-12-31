/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/FiniteTypeOnSiteEpi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
import Preliminaries.ModulesOnSites.Sheaf.EpiOver

/-!
# Quotients of sheaves of modules of finite type on a site

## Main results

* `DCAG.SheafOfModules.isFiniteTypeOnSite_of_epi`: a quotient of a sheaf of modules of finite type
  is of finite type.

## References

* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite SheafOfModules

universe u v w

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- A quotient of a sheaf of modules with finitely many global generators has finitely many global
generators. -/
theorem hasFiniteGlobalGenerators_of_epi
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J AddCommGrpCat.{max u v w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v w}]
    {M N : SheafOfModules.{w} R} (q : M ⟶ N) [Epi q]
    (hM : M.HasFiniteGlobalGenerators) : N.HasFiniteGlobalGenerators := by
  have hpc : PreservesColimitsOfSize.{0, 0}
      (uliftForPresentationFunctor.{u, v, w, w, max u v w} (R := R)) :=
    have := uliftForPresentationFunctor_preservesColimits.{u, v, w, w, max u v w} (R := R)
    preservesColimitsOfSize_shrink _
  have hu : Epi ((uliftForPresentationFunctor.{u, v, w, w, max u v w} (R := R)).map q) :=
    inferInstance
  obtain ⟨n, P, ι, hP, π, hπ⟩ := hM
  exact ⟨n, P, ι, hP, _, @epi_comp _ _ _ _ _ π hπ _ hu⟩

/-- A quotient of a sheaf of modules of finite type on a site is of finite type. -/
theorem isFiniteTypeOnSite_of_epi
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{max u v w}]
    [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v w}]
    {M N : SheafOfModules.{w} R} (p : M ⟶ N) [Epi p]
    (hM : M.IsFiniteTypeOnSite) : N.IsFiniteTypeOnSite := by
  refine ⟨fun U => ?_⟩
  obtain ⟨I, V, f, hf, h⟩ := hM.locally_finitelyGenerated U
  refine ⟨I, V, f, hf, fun i => ?_⟩
  have := EpiMono.epi_over p (V i)
  exact hasFiniteGlobalGenerators_of_epi (p.over (V i)) (h i)

end DCAG.SheafOfModules

end
