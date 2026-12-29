/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/ExactDerivedHomologyComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import SchemeTheory.EtaleCohomology.Comparison.DerivedFunctor

/-!
# The homology comparison on the derived category is compatible with composition

For an exact additive functor `E : 𝒜 ⥤ ℬ` of abelian categories with derived categories,
`DCAG.DerivedFunctor.derivedHomologyIso` is the comparison `H^i(E(K)) ≅ E(H^i(K))` for the
degreewise action of `E` on the unbounded derived category. It is the comparison on complexes
descended along the localization `Q : C(𝒜) ⥤ D(𝒜)`, so it is determined by, and computed on the
image of `Q` by, the comparison on complexes. This file records that computation and deduces
that the comparison is compatible with composition of exact functors: for `F : 𝒜 ⥤ ℬ` and
`G : ℬ ⥤ 𝒞` the comparison for `F ⋙ G` is the comparison for `G`, followed by `G` applied to
the comparison for `F`, the two degreewise actions having first been identified.

## Main results

* `DCAG.DerivedFunctor.mapDerivedCategoryCompIso`: the comparison of the degreewise action of
  a composite of exact functors with the composite of the degreewise actions, together with its
  value on the image of the localization,
  `DCAG.DerivedFunctor.mapDerivedCategoryCompIso_hom_app_Q`.

## Implementation notes

The composition law is proved first on the image of the localization, with the comparison of the
two degreewise actions written out through
`CategoryTheory.Functor.mapDerivedCategoryFactors` rather than named, and only then upgraded to
every object: a natural transformation out of `D(𝒜)` is determined by its restriction along `Q`,
which is `CategoryTheory.Localization.natTrans_ext`. Both forms are kept, because the written-out
one is what a consumer meeting the degreewise actions through their factorizations rewrites with.

The comparison `mapDerivedCategoryCompIso` needs no datum beyond the two functors: the
degreewise action of `F ⋙ G` on complexes *is* the composite of the two degreewise actions, so
the isomorphism of the restrictions along `Q` which the universal property of the localization
consumes is the identity.

## References

* [Stacks Project, Tag 0EZF](https://stacks.math.columbia.edu/tag/0EZF)
* [Stacks Project, Tag 03Q8](https://stacks.math.columbia.edu/tag/03Q8)

Tags covered: none.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace DCAG.DerivedFunctor

section Derived

variable {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B]

variable {C : Type u₃} [Category.{v₃} C] [Abelian C] [HasDerivedCategory C]
  (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] (i : ℤ)

/-- **The composite of the degreewise actions of two exact functors on the unbounded derived
category is the degreewise action of the composite.** Both sides lift the degreewise action of
`F ⋙ G` on complexes along the localization `Q : C(𝒜) ⥤ D(𝒜)`, the left hand side because each
factor lifts the degreewise action of that factor. -/
def mapDerivedCategoryCompIso :
    F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅ (F ⋙ G).mapDerivedCategory :=
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
      (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      (F.mapDerivedCategory ⋙ G.mapDerivedCategory) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.mapDerivedCategoryFactors G.mapDerivedCategory ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (F.mapHomologicalComplex (ComplexShape.up ℤ))
        G.mapDerivedCategoryFactors⟩
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    ((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (F.mapDerivedCategory ⋙ G.mapDerivedCategory) ((F ⋙ G).mapDerivedCategory) (Iso.refl _)

end Derived

end DCAG.DerivedFunctor

end
