/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/DegreeZeroTensorProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.DegreeZeroComparison
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Preliminaries.CohomologyOnSites.DerivedTensor.BoundedAbove
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.FlatnessAndRightExactness
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorSingleSecondFactor
public import Preliminaries.CohomologyOnSites.DerivedTensor.DegreeZero

/-!
# The top cohomology of the derived tensor product of two modules

Let `(C, O)` be a ringed site and let `F` and `G` be sheaves of `O`-modules. Placing both in
degree zero of `D(Mod(O))`, the derived tensor product `F[0] ⊗^L_O G[0]` lies in `D^{≤ 0}` and
its cohomology in the top degree is the ordinary tensor product:

`H⁰(F[0] ⊗^L_O G[0]) ≅ F ⊗_O G`,

with **no flatness hypothesis on either factor**. Shifting the second factor into degree one,
`H¹(F[0] ⊗^L_O G[1]) ≅ F ⊗_O G`.

## Main results

* `DCAG.SheafOfModules.DerivedTensorProduct.exists_flat_resolution`: a module placed in
  degree zero is quasi-isomorphic to a complex of flat modules vanishing in positive degrees.
* `DCAG.SheafOfModules.DerivedTensorProduct.nonempty_homologyZeroTensorIso`: the isomorphism
  `H⁰(F[0] ⊗^L_O G[0]) ≅ F ⊗_O G`.
* `DCAG.SheafOfModules.DerivedTensorProduct.nonempty_homologyOneTensorSingleOneIso`: the same
  isomorphism with the second factor in degree one, `H¹(F[0] ⊗^L_O G[1]) ≅ F ⊗_O G`.

## Implementation notes

Resolve `F[0]` by a complex `P` of flat modules that vanishes in positive degrees. It is K-flat, so
`F[0] ⊗^L_O G[0]` is the total tensor complex, which is `p ↦ P^p ⊗_O G`
(`CochainComplex.KFlatBifunctor.totalSingleIso`). The functor `· ⊗_O G` is right exact, so the
cohomology of this complex in degree zero is `F ⊗_O G`. The degree-one statement follows, since the
derived tensor product commutes with the shift in its second variable.

The statements are `Nonempty` of an isomorphism, since the resolution is only known to exist.

## References

* [Stacks Project, Tag 05T7](https://stacks.math.columbia.edu/tag/05T7)
* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u d

namespace DCAG.SheafOfModules.DerivedTensorProduct

open AlgebraicGeometry

variable {Y : RingedSite.{u, u, u}}
  [HasSheafify Y.J AddCommGrpCat.{u}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (RingedSite.Modules.{u, u, u} Y)]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u} Y.O).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u} Y.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u, u, u} Y) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor Y.O)
      (ComplexShape.up ℤ)]

omit [HasDerivedCategory.{d} (RingedSite.Modules.{u, u, u} Y)]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.O).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u, u, u} Y) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor Y.O)
      (ComplexShape.up ℤ)] in
/-- **A flat resolution of a module placed in degree zero.** Every sheaf of `O`-modules `F`
admits a quasi-isomorphism `P ⟶ F[0]` from a cochain complex `P` of *flat* `O`-modules which
vanishes in positive degrees, since every module is a quotient of a flat one
(`DCAG.SheafOfModules.FlatTensorShortExact.exists_epi_from_flat`). -/
theorem exists_flat_resolution (F : RingedSite.Modules.{u, u, u} Y) :
    ∃ (P : CochainComplex (RingedSite.Modules.{u, u, u} Y) ℤ)
      (p : P ⟶ (HomologicalComplex.single (RingedSite.Modules.{u, u, u} Y)
        (ComplexShape.up ℤ) 0).obj F),
      QuasiIso p ∧ P.IsStrictlyLE 0 ∧
        ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := Y.O) (P.X i) := by
  have hF := (inferInstance : CochainComplex.IsStrictlyLE
    ((HomologicalComplex.single (RingedSite.Modules.{u, u, u} Y) (ComplexShape.up ℤ) 0).obj F) 0)
  obtain ⟨P, p, -, hp, hflat, hLE⟩ :=
    (CochainComplex.exists_quasiIso_prop
      (DCAG.DerivedTensor.RingedSite.flatModules Y.O)
      (fun M => by
        obtain ⟨N, π, hN, hπ⟩ :=
          DCAG.SheafOfModules.FlatTensorShortExact.exists_epi_from_flat Y.O M
        exact ⟨N, hN, π, hπ⟩) 0).1
      ((HomologicalComplex.single (RingedSite.Modules.{u, u, u} Y)
        (ComplexShape.up ℤ) 0).obj F)
  exact ⟨P, p, hp, hLE, hflat⟩

/-- **The degree-zero cohomology of the derived tensor product of two modules is their ordinary
tensor product**, `H⁰(F[0] ⊗^L_O G[0]) ≅ F ⊗_O G`, with no flatness hypothesis on either
factor. See the module documentation for the proof. -/
theorem nonempty_homologyZeroTensorIso (T : DerivedTensorProduct.{u, u, u, d} Y)
    (F G : RingedSite.Modules.{u, u, u} Y) :
    Nonempty ((DerivedCategory.homologyFunctor (RingedSite.Modules.{u, u, u} Y) 0).obj
        ((T.tensor.obj
            ((DerivedCategory.singleFunctor (RingedSite.Modules.{u, u, u} Y) 0).obj F)).obj
          ((DerivedCategory.singleFunctor (RingedSite.Modules.{u, u, u} Y) 0).obj G)) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor Y.O).obj F).obj G) := by
  obtain ⟨P, p, hp, hLE, hflat⟩ := exists_flat_resolution (Y := Y) F
  have := hp
  have := hLE
  have hPk : IsKFlat Y.O P :=
    DCAG.SheafOfModules.kFlat_of_boundedAbove_of_flat Y.O P ⟨0, hLE⟩ hflat
  have hcol := DCAG.SheafOfModules.preservesFiniteColimits_sheafTensorFlipObj Y.O G
  have hiso : IsIso (HomologicalComplex.homologyMap
      ((((DCAG.SheafOfModules.Tensor.sheafTensor Y.O).flip.obj G).mapHomologicalComplex
        (ComplexShape.up ℤ)).map p) 0) :=
    have : IsIso (HomologicalComplex.homologyMap p 0) :=
      (quasiIsoAt_iff_isIso_homologyMap p 0).mp inferInstance
    HomologicalComplex.isIso_homologyMap_mapHomologicalComplex_zero _ p
  refine ⟨(DerivedCategory.homologyFunctor (RingedSite.Modules.{u, u, u} Y) 0).mapIso
      ((T.tensor.mapIso (asIso (DerivedCategory.Q.map p))).app
        (DerivedCategory.Q.obj ((HomologicalComplex.single (RingedSite.Modules.{u, u, u} Y)
          (ComplexShape.up ℤ) 0).obj G))).symm ≪≫
    (DerivedCategory.homologyFunctor (RingedSite.Modules.{u, u, u} Y) 0).mapIso
      (T.comparisonLeft P _ hPk) ≪≫
    (DerivedCategory.homologyFunctorFactors (RingedSite.Modules.{u, u, u} Y) 0).app _ ≪≫
    (HomologicalComplex.homologyFunctor (RingedSite.Modules.{u, u, u} Y)
      (ComplexShape.up ℤ) 0).mapIso
      (CochainComplex.KFlatBifunctor.totalSingleIso
        (DCAG.SheafOfModules.Tensor.sheafTensor Y.O) P G) ≪≫
    @asIso _ _ _ _ _ hiso ≪≫
    HomologicalComplex.homologyMapIso
      ((HomologicalComplex.singleMapHomologicalComplex
        ((DCAG.SheafOfModules.Tensor.sheafTensor Y.O).flip.obj G)
        (ComplexShape.up ℤ) 0).app F) 0 ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0
      (((DCAG.SheafOfModules.Tensor.sheafTensor Y.O).flip.obj G).obj F)⟩

/-- **The derived tensor product of a module in degree zero with a module in degree one has
first cohomology the ordinary tensor product**, `H¹(F[0] ⊗^L_O G[1]) ≅ F ⊗_O G`.

`G[1]` is `G[0]` shifted by `-1`, the derived tensor product commutes with that shift in its
second variable, and `H¹` of a `(-1)`-shift is `H⁰`; so this is
`DCAG.SheafOfModules.DerivedTensorProduct.nonempty_homologyZeroTensorIso`. -/
theorem nonempty_homologyOneTensorSingleOneIso (T : DerivedTensorProduct.{u, u, u, d} Y)
    (F G : RingedSite.Modules.{u, u, u} Y) :
    Nonempty ((DerivedCategory.homologyFunctor (RingedSite.Modules.{u, u, u} Y) 1).obj
        ((T.tensor.obj
            ((DerivedCategory.singleFunctor (RingedSite.Modules.{u, u, u} Y) 0).obj F)).obj
          ((DerivedCategory.singleFunctor (RingedSite.Modules.{u, u, u} Y) 1).obj G)) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor Y.O).obj F).obj G) := by
  obtain ⟨e⟩ := nonempty_homologyZeroTensorIso T F G
  refine ⟨(DerivedCategory.homologyFunctor (RingedSite.Modules.{u, u, u} Y) 1).mapIso
      ((T.tensor.obj ((DerivedCategory.singleFunctor
          (RingedSite.Modules.{u, u, u} Y) 0).obj F)).mapIso
        (((DerivedCategory.singleFunctors (RingedSite.Modules.{u, u, u} Y)).shiftIso
          (-1) 1 0 (by ring)).app G).symm) ≪≫
    (DerivedCategory.homologyFunctor (RingedSite.Modules.{u, u, u} Y) 1).mapIso
      (((T.tensor.obj ((DerivedCategory.singleFunctor
          (RingedSite.Modules.{u, u, u} Y) 0).obj F)).commShiftIso (-1 : ℤ)).app
        ((DerivedCategory.singleFunctor (RingedSite.Modules.{u, u, u} Y) 0).obj G)) ≪≫
    ?_ ≪≫ e⟩
  exact (Functor.shiftIso (DerivedCategory.homologyFunctor (RingedSite.Modules.{u, u, u} Y) 0)
    (-1) 1 0 (by ring)).app _

end DCAG.SheafOfModules.DerivedTensorProduct

end
