/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/LocallyFiniteFreeSummandSource.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/
LocallyFiniteFreeSummandDerivedHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; two files in one; docstrings;
shorter proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomRestriction
public import Preliminaries.CohomologyOnSites.Slice.QuasiIsomorphismLocality
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexComparison
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomFiniteFree
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomRestriction
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleDualEvaluation
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Modules that are locally direct summands of finite free modules

Let `(C, O)` be a ringed site and `A` an `O`-module that is locally a direct summand of a finite
free module, for example an invertible module. Then `SheafHom(A[-k], -)` preserves
quasi-isomorphisms, and its class is the derived internal Hom.

## Main definitions

* `AlgebraicGeometry.RingedSite.IsLocallyFiniteFreeSummand`

## Main results

* `AlgebraicGeometry.RingedSite.homMap_single_quasiIso_of_isLocallyFiniteFreeSummand`
* `AlgebraicGeometry.RingedSite.isLocallyFiniteFreeSummand_of_isInvertible`
* `AlgebraicGeometry.RingedSite.strictlyPerfectHomComparison_isIso_of_isLocallyFiniteFreeSummand`,
  `AlgebraicGeometry.RingedSite.strictlyPerfectHomComparison_isIso_of_isInvertible`

## Implementation notes

The modules on `C/V` are the modules over `(X.over V).O` and over `X.O|_V`. The two sheaves of rings
agree after unfolding the functors that are `implicit_reducible` in this file.

## References

* [Stacks Project, Tag 08JH](https://stacks.math.columbia.edu/tag/08JH)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u d

namespace AlgebraicGeometry.RingedSite

attribute [local implicit_reducible]
  CategoryTheory.sheafCompose
  CategoryTheory.Functor.sheafPushforwardContinuous
  SheafOfModules.pushforward
  SheafOfModules.overFunctor

variable (X : RingedSite.{u, u, u})

/-- The module `M` is locally a direct summand of a finite free module: the final object has a
covering by objects `V` such that `M|_V` is a direct summand of some `O_V^r`. -/
@[sga "6 II 2.0" "special case"]
def IsLocallyFiniteFreeSummand
    (M : SheafOfModules.{u} (ringSheaf X.O)) : Prop :=
  ∃ (ι : Type u) (V : ι → X.C), X.J.CoversTop V ∧
    ∀ i, IsFiniteFreeSummand (X.over (V i)) (M.over (V i))

/-- The restriction of `M[-k]` to `C/V` is `M|_V[-k]`. -/
def restrictSingleIso (M : SheafOfModules.{u} (ringSheaf X.O))
    (V : X.C) (k : ℤ) :
    restrictComplex X ((HomologicalComplex.single
        (SheafOfModules.{u} (ringSheaf X.O))
        (ComplexShape.up ℤ) k).obj M) V ≅
      (HomologicalComplex.single
        (SheafOfModules.{u} ((ringSheaf X.O).over V))
        (ComplexShape.up ℤ) k).obj (M.over V) :=
  (HomologicalComplex.singleMapHomologicalComplex
    (SheafOfModules.overFunctor.{u} (ringSheaf X.O) V)
    (ComplexShape.up ℤ) k).app M

/-- Let `A` be locally a direct summand of a finite free module, and let `F ⟶ G` be a
quasi-isomorphism. Then `SheafHom(A[-k], F) ⟶ SheafHom(A[-k], G)` is a quasi-isomorphism. -/
theorem homMap_single_quasiIso_of_isLocallyFiniteFreeSummand
    {F G : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (f : F ⟶ G) [QuasiIso f] (k : ℤ)
    {A : SheafOfModules.{u} (ringSheaf X.O)}
    (hA : IsLocallyFiniteFreeSummand X A) :
    QuasiIso (homMap X
      (𝟙 ((HomologicalComplex.single
        (SheafOfModules.{u} (ringSheaf X.O))
        (ComplexShape.up ℤ) k).obj A)) f) := by
  obtain ⟨ι, V, hV, hloc⟩ := hA
  let E := (HomologicalComplex.single (SheafOfModules.{u} (ringSheaf X.O))
    (ComplexShape.up ℤ) k).obj A
  refine DCAG.SheafOfModules.quasiIso_of_coversTop hV (homMap X (𝟙 E) f) fun i ↦ ?_
  have hf : QuasiIso (restrictComplexMap X (V i) f) :=
    have : (SheafOfModules.overFunctor.{u} (ringSheaf X.O) (V i)).PreservesHomology :=
      DCAG.SheafOfModules.preservesHomology_overFunctor (V i)
    inferInstance
  have hA : QuasiIso (homMap (X.over (V i)) (𝟙 (restrictComplex X E (V i)))
      (restrictComplexMap X (V i) f)) :=
    homMap_quasiIso_of_retract (X.over (V i)) (restrictSingleIso X A (V i) k).retract _
      (homMap_single_quasiIso_of_isFiniteFreeSummand (X.over (V i)) _ hf k (hloc i))
  refine (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (sheafHomRestrictionComplexIso X (V i) E F)
    (sheafHomRestrictionComplexIso X (V i) E G) ?_)).2 hA
  exact ((sheafHomRestrictionComplexIso_natural X (V i) (𝟙 E) f).trans (congrArg (fun k ↦ _ ≫
    homMap (X.over (V i)) k (restrictComplexMap X (V i) f))
      (CategoryTheory.Functor.map_id _ E))).symm

/-- An invertible module is locally a direct summand of a finite free module. -/
theorem isLocallyFiniteFreeSummand_of_isInvertible
    [HasWeakSheafify X.J AddCommGrpCat.{u}]
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ V : X.C, HasWeakSheafify (X.J.over V) AddCommGrpCat.{u}]
    [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (L : SheafOfModules.{u} (ringSheaf X.O))
    [DCAG.SheafOfModules.IsInvertible X.O.obj
      (ringSheaf X.O).property L] :
    IsLocallyFiniteFreeSummand X L :=
  ⟨DCAG.SheafOfModules.InvertibleSummandIndex X.O.obj
      (ringSheaf X.O).property L,
    DCAG.SheafOfModules.invertibleSummandObj,
    DCAG.SheafOfModules.coversTop_invertibleSummandObj _ _ _, fun k ↦
      isFiniteFreeSummand_of_retract_free (X.over _)
    (ULift.{u} (Fin (DCAG.SheafOfModules.invertibleSummandRank k)))
    (DCAG.SheafOfModules.invertibleSummandRetract k)⟩

variable [HasDerivedCategory.{d} (SheafOfModules.{u} (ringSheaf X.O))]
  (D : DerivedInternalHom.{u, d} X)

/-- Let `A` be locally a direct summand of a finite free module. Then the comparison
`Q(SheafHom(A[-k], F)) ⟶ RSheafHom(A[-k], F)` is an isomorphism. -/
theorem strictlyPerfectHomComparison_isIso_of_isLocallyFiniteFreeSummand
    (k : ℤ) {A : SheafOfModules.{u} (ringSheaf X.O)}
    (hA : IsLocallyFiniteFreeSummand X A)
    (F : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    IsIso (strictlyPerfectHomComparison X D
      ((HomologicalComplex.single (SheafOfModules.{u} (ringSheaf X.O))
        (ComplexShape.up ℤ) k).obj A) F) :=
  (strictlyPerfectHomComparison_isIso_iff X D _ F).2
    (homMap_single_quasiIso_of_isLocallyFiniteFreeSummand X
      ((kInjectiveAugmentation X).app F) k hA)

/-- For an invertible module `L` the comparison `Q(SheafHom(L[-k], F)) ⟶ RSheafHom(L[-k], F)` is an
isomorphism. -/
theorem strictlyPerfectHomComparison_isIso_of_isInvertible
    [HasWeakSheafify X.J AddCommGrpCat.{u}]
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ V : X.C, HasWeakSheafify (X.J.over V) AddCommGrpCat.{u}]
    [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (k : ℤ) (L : SheafOfModules.{u} (ringSheaf X.O))
    [DCAG.SheafOfModules.IsInvertible X.O.obj
      (ringSheaf X.O).property L]
    (F : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    IsIso (strictlyPerfectHomComparison X D
      ((HomologicalComplex.single (SheafOfModules.{u} (ringSheaf X.O))
        (ComplexShape.up ℤ) k).obj L) F) :=
  strictlyPerfectHomComparison_isIso_of_isLocallyFiniteFreeSummand X D k
    (isLocallyFiniteFreeSummand_of_isInvertible X L) F

end AlgebraicGeometry.RingedSite

end
