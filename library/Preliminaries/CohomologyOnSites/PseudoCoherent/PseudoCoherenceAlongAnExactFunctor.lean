/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/PseudoCoherent/
PseudoCoherenceAlongAnExactFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the lemmas on approximations went
to other files; one theorem on the derived category instead of two; docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Preliminaries.CohomologyOnSites.PseudoCoherent.StrictlyPerfectApproximations
public import Preliminaries.SitesAndSheaves.CoversTopRefinement

/-!
# Pseudo-coherence along an exact functor

Let `X` and `Y` be ringed sites and `u` a continuous functor from the site of `Y` to that of `X`
whose values cover the final object. Let `F` be an additive functor from the modules on `Y` to those
on `X`. Suppose that for every object `W` it induces an exact functor `G W` between the modules on
the slices `Y/W` and `X/u(W)` that sends the unit to the unit. Then `F` preserves
`m`-pseudo-coherent complexes and, if it is exact, `m`-pseudo-coherent objects of the derived
category.

## Main definitions

* `AlgebraicGeometry.RingedSite.squareComplexIso`: the compatibility of `F` and `G W`, for
  complexes.

## Main results

* `AlgebraicGeometry.RingedSite.isPseudoCoherentComplexFrom_mapHomologicalComplex`
* `AlgebraicGeometry.RingedSite.isPseudoCoherentFrom_mapDerivedCategory`

## References

* [Stacks Project, Tag 08FT](https://stacks.math.columbia.edu/tag/08FT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe uX vX uY vY w dX dY

namespace AlgebraicGeometry.RingedSite

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
  [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ W : Y.C, HasSheafify (Y.J.over W) AddCommGrpCat.{w}]
  [∀ W : Y.C, (Y.J.over W).WEqualsLocallyBijective AddCommGrpCat.{w}]
  (u : Y.C ⥤ X.C) (F : SheafOfModules.{w} (ringSheaf Y.O) ⥤ SheafOfModules.{w} (ringSheaf X.O))
  (G : ∀ W : Y.C, SheafOfModules.{w} ((ringSheaf Y.O).over W) ⥤
    SheafOfModules.{w} ((ringSheaf X.O).over (u.obj W)))

omit [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ W : Y.C, HasSheafify (Y.J.over W) AddCommGrpCat.{w}]
  [∀ W : Y.C, (Y.J.over W).WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The isomorphism between `G W (M|_W)` and `(F M)|_{u(W)}`, for complexes. -/
def squareComplexIso [F.Additive] (W : Y.C) [(G W).Additive]
    (sq : SheafOfModules.overFunctor.{w} (ringSheaf Y.O) W ⋙ G W ≅
      F ⋙ SheafOfModules.overFunctor.{w} (ringSheaf X.O) (u.obj W)) :
    (SheafOfModules.overFunctor.{w} (ringSheaf Y.O) W).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (G W).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ (SheafOfModules.overFunctor.{w} (ringSheaf X.O)
        (u.obj W)).mapHomologicalComplex (ComplexShape.up ℤ) :=
  Functor.mapHomologicalComplexCompIso (Iso.refl _) _ ≪≫ NatIso.mapHomologicalComplex sq _ ≪≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl _) _).symm

/-- `F` preserves `m`-pseudo-coherent complexes. -/
theorem isPseudoCoherentComplexFrom_mapHomologicalComplex [F.Additive] [u.IsContinuous Y.J X.J]
    (hTop : X.J.CoversTop u.obj) [∀ W : Y.C, (G W).Additive]
    [∀ W : Y.C, PreservesFiniteLimits (G W)] [∀ W : Y.C, PreservesFiniteColimits (G W)]
    (e : ∀ W : Y.C, (G W).obj (SheafOfModules.unit ((ringSheaf Y.O).over W)) ≅
      SheafOfModules.unit ((ringSheaf X.O).over (u.obj W)))
    (sq : ∀ W : Y.C, SheafOfModules.overFunctor.{w} (ringSheaf Y.O) W ⋙ G W ≅
      F ⋙ SheafOfModules.overFunctor.{w} (ringSheaf X.O) (u.obj W))
    (K : CochainComplex (SheafOfModules.{w} (ringSheaf Y.O)) ℤ) (m : ℤ)
    (hK : Y.IsPseudoCoherentComplexFrom K m) :
    X.IsPseudoCoherentComplexFrom ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) m := by
  refine (X.isPseudoCoherentComplexFrom_iff_approximationSieve_mem _ m).2 fun U ↦
    X.J.superset_covering ?_ (GrothendieckTopology.coversTop_obj_subtype u Y.J X.J hTop
      (Y.HasStrictlyPerfectApproximation K m) hK U)
  rintro V g ⟨⟨W, hW⟩, ⟨k⟩⟩
  exact HasStrictlyPerfectApproximation.of_hom X
    (hW.map (G W) (e W) ((squareComplexIso u F G W (sq W)).app K)) k

/-- **Pseudo-coherence along an exact functor.** If `F` is exact, then its derived functor preserves
`m`-pseudo-coherent objects. The properties of `F` and `G` are explicit arguments, for the functors
in the applications have no instances. -/
@[sga "6 I 2.13" "special case"]
theorem isPseudoCoherentFrom_mapDerivedCategory
    [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify Y.J AddCommGrpCat.{w}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasDerivedCategory.{dY} (SheafOfModules.{w} (ringSheaf Y.O))]
    [HasDerivedCategory.{dX} (SheafOfModules.{w} (ringSheaf X.O))]
    (_ : F.Additive) (_ : PreservesFiniteLimits F) (_ : PreservesFiniteColimits F)
    (_ : ∀ W : Y.C, (G W).Additive) (_ : ∀ W : Y.C, PreservesFiniteLimits (G W))
    (_ : ∀ W : Y.C, PreservesFiniteColimits (G W)) (_ : u.IsContinuous Y.J X.J)
    (hTop : X.J.CoversTop u.obj)
    (e : ∀ W : Y.C, (G W).obj (SheafOfModules.unit ((ringSheaf Y.O).over W)) ≅
      SheafOfModules.unit ((ringSheaf X.O).over (u.obj W)))
    (sq : ∀ W : Y.C, SheafOfModules.overFunctor.{w} (ringSheaf Y.O) W ⋙ G W ≅
      F ⋙ SheafOfModules.overFunctor.{w} (ringSheaf X.O) (u.obj W))
    (E : DerivedCategory (SheafOfModules.{w} (ringSheaf Y.O))) (m : ℤ)
    (hE : Y.IsPseudoCoherentFrom E m) : X.IsPseudoCoherentFrom (F.mapDerivedCategory.obj E) m :=
  let ⟨K, hK, ⟨i⟩⟩ := hE
  ⟨_, isPseudoCoherentComplexFrom_mapHomologicalComplex u F G hTop e sq K m hK,
    ⟨(F.mapDerivedCategoryFactors.app K).symm ≪≫ F.mapDerivedCategory.mapIso i⟩⟩

end AlgebraicGeometry.RingedSite

end
