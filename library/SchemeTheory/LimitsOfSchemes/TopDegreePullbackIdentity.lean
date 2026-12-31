/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/TopDegreePullbackIdentity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Preliminaries.DerivedCategories.TopDegreeBaseChange.TopSingleProjection
public import Preliminaries.DerivedCategories.DerivedCategory.TruncGELTSingle
public import SchemeTheory.LimitsOfSchemes.BaseChangeVanishing
public import SchemeTheory.LimitsOfSchemes.DerivedPullbackTopDegree
public import Preliminaries.CohomologyOfSheaves.Perfect.SupportClosedSubset.AugmentationInvertedByDerivedFunctor

/-!
# The top-degree pullback comparison on cycle classes

Let `f : X ⟶ Y` be a morphism of ringed spaces and `K` an object of the derived category of
`𝒪_Y`-modules with no cohomology above degree `d`. The isomorphism `Hᵈ(Lf^* K) ≅ f^* Hᵈ(K)` is
`Hᵈ` of `Lf^*` applied to the canonical map `κ : K ⟶ Hᵈ(K)[-d]`, followed by the degree-`d`
counit at the single complex `Hᵈ(K)[-d]`. For a representative `P` of `K` with no terms above
`d`, the pullback of the cohomology class of `P`, carried through this isomorphism and the
derived-pullback comparison at `P`, is the canonical map `f^* Hᵈ(P) ⟶ Hᵈ(f^* P)`.

In the situation of [Stacks, Tag 0EX3] this gives the description of
`topDirectImagePullbackIso` on cycle classes, for every representative of
`Rf'_*(F'[0])`.

## Implementation notes

`DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f` is a natural
transformation `Qh ⋙ Lf^* ⟶ f^*(-) ⋙ Qh`, so its component at `quot P` has target
`(f^*(-) ⋙ Qh).obj (quot P)`, which is only definitionally equal to `Qh.obj (quot (f^* P))`. A
goal mixing the two spellings is not type-correct at `implicit` transparency, and `rw`,
`simp only` and `Category.assoc` all fail on it. The geometry-free theorem
`DCAG.RepresentativeSingle.classOfRepresentative_comp_eq_mapHomology` therefore takes the two
components and the naturality square between them as hypotheses, and the naturality square is
passed in argument position, where the definitional equality is checked at default transparency.

`CochainComplex.IsStrictlyLE` is an explicit argument of `representativeClass_comp_eq_mapHomology`:
at the two definitionally equal spellings of the category of modules on a ringed space it is not
found by instance search.

`homologyDerivedPullbackSingleMap_eq` keeps the composite under one `Hᵈ`: distributing `Hᵈ` over
it by `Functor.map_comp` at the `SheafOfModules (structureSheafRing _)` spelling times out, while
distributing inside the geometry-free theorem, where the categories are abstract, is cheap.

## References

* [Stacks Project, Tag 0EX3](https://stacks.math.columbia.edu/tag/0EX3)
* [Stacks Project, Tag 0BDL](https://stacks.math.columbia.edu/tag/0BDL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Category AlgebraicGeometry
open RingedSpaceModuleAdjunction HomologicalComplex
open DCAG.TopSingleProjection
namespace DCAG.AlgebraicGeometry.TopDegreeBaseChange

open DerivedCategory

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] RingedSpaceModuleAdjunction.preservesFiniteColimits_modulePullback

section Generic

variable {C₁ C₂ : Type*} [Category C₁] [Category C₂] [Abelian C₁] [Abelian C₂]
  (T : C₁ ⥤ C₂) [T.Additive]

/-- In every degree `n`, the component at `M` of
`CategoryTheory.Functor.mapHomotopyCategorySingleFunctor` is the image in the homotopy category
of the component of `HomologicalComplex.singleMapHomologicalComplex`. -/
theorem mapHomotopyCategorySingleFunctor_hom_app_eq (n : ℤ) (M : C₁) :
    (T.mapHomotopyCategorySingleFunctor n).hom.app M =
      (HomotopyCategory.quotient C₂ (ComplexShape.up ℤ)).map
        ((singleMapHomologicalComplex T (ComplexShape.up ℤ) n).hom.app M) := by
  have h1 : (HomotopyCategory.singleFunctorPostcompQuotientIso C₁ n).hom.app M = 𝟙 _ := rfl
  have h2 : (T.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app
      ((CochainComplex.singleFunctor C₁ n).obj M) = 𝟙 _ := rfl
  have h3 : (HomotopyCategory.singleFunctorPostcompQuotientIso C₂ n).inv.app (T.obj M)
      = 𝟙 _ := rfl
  dsimp only [Functor.mapHomotopyCategorySingleFunctor]
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.associator_inv_app, Iso.symm_hom, h1, h2, h3]
  change (T.mapHomotopyCategory (ComplexShape.up ℤ)).map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
      (HomotopyCategory.quotient C₂ (ComplexShape.up ℤ)).map
        ((singleMapHomologicalComplex T (ComplexShape.up ℤ) n).hom.app M) ≫ 𝟙 _ ≫ 𝟙 _ = _
  refine Eq.trans (congrArg (fun g => g ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
    (HomotopyCategory.quotient C₂ (ComplexShape.up ℤ)).map
      ((singleMapHomologicalComplex T (ComplexShape.up ℤ) n).hom.app M) ≫ 𝟙 _ ≫ 𝟙 _)
    ((T.mapHomotopyCategory (ComplexShape.up ℤ)).map_id _)) ?_
  simp only [Category.comp_id, Category.id_comp]

end Generic

section Single

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

/-- The identification `homologySingleIso N d` of `Hᵈ` of the single object `N[-d]` of the
derived category is the component at `N` of `DerivedCategory.singleFunctorCompHomologyFunctorIso`.
-/
theorem homologySingleIso_hom (N : C) (d : ℤ) :
    (homologySingleIso N d).hom =
      (singleFunctorCompHomologyFunctorIso C d).hom.app N :=
  (singleFunctorCompHomologyFunctorIso_hom_app N d).symm

end Single

end DCAG.AlgebraicGeometry.TopDegreeBaseChange

end
