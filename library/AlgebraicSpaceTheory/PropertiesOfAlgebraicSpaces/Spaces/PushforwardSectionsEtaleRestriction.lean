/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PushforwardSectionsEtaleRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SpacesEtalePostcompProductNaturality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardEtaleBaseChange

/-!
# The terms of the sequence `0 → f_*F → a_*(F|_U) → b_*(F|_R)` on sections

Let `f : X ⟶ Y` be a morphism of algebraic spaces, `τ : U ⟶ X` an étale morphism and `a = τ ≫ f`.
For a sheaf of sets `G` on the small étale site of `X`, with extension `G'` to all algebraic spaces
étale over `X`, the sections of `a_*(G|_U)` over `V` are the sections of `G'` over the product
`U ⨯ (V ×_Y X)`. For a second étale morphism `ρ = θ ≫ τ`, the arrow `a_*(G|_U) ⟶ (ρ ≫ f)_*(G|_R)`
(`AlgebraicGeometry.Space.chartDirectImageParallelArrow`) is the restriction along the morphism of
products given by `θ`.

## Main definitions

* `AlgebraicGeometry.Space.spacesEtaleExtensionRestrictionIso`: extension commutes with étale
  restriction.
* `AlgebraicGeometry.Space.directImageEtaleRestrictionSectionsIso`: the sections of `a_*(G|_U)`.
* `AlgebraicGeometry.Space.directImageEtaleRestrictionParallel`: the arrow given by `θ`.

## Main results

* `AlgebraicGeometry.Space.directImageEtaleRestrictionParallel_sectionsIso`: this arrow in terms of
  the products.

## References

* [Stacks Project, Tag 03M8](https://stacks.math.columbia.edu/tag/03M8)
* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
* [Stacks Project, Tag 03LR](https://stacks.math.columbia.edu/tag/03LR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X U R Y : AlgebraicSpaces B S hS} (τ : U ⟶ X) (hτ : IsEtale B S hS τ.hom)
    {ρ : R ⟶ X} (hρ : IsEtale B S hS ρ.hom) (θ : R ⟶ U) (hθ : θ ≫ τ = ρ) (f : X ⟶ Y)

/-! ### The counit of the base-change adjunction is the second projection -/

/-- The counit of the base change along `τ` at `W` is the projection `U ×_X W ⟶ W`. -/
theorem spacesEtalePostcompBaseChangeAdjunction_counit_app_eq (W : SpacesEtale B S hS X) :
    (spacesEtalePostcompBaseChangeAdjunction B S hS τ hτ).counit.app W =
      postcompBaseChangeSnd B S hS τ hτ (spacesBaseChange B S hS τ) W := rfl

/-! ### The extension of an étale restriction is the restriction of the extension -/

/-- The extension of a sheaf of sets from the small étale site to all étale algebraic spaces
commutes with the restriction along an étale morphism `τ : U ⟶ X`. -/
noncomputable def spacesEtaleExtensionRestrictionIso :
    smallEtaleSetRestriction B S hS τ hτ ⋙
        (smallEtaleComparisonRestriction B S hS U).asEquivalence.inverse ≅
      (smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse ⋙
        spacesEtaleSetRestriction B S hS τ hτ :=
  Functor.isoWhiskerRight (smallEtaleSetRestrictionConjIso B S hS τ hτ)
      (smallEtaleComparisonRestriction B S hS U).asEquivalence.inverse ≪≫
    Functor.isoWhiskerLeft (smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse
      (Functor.isoWhiskerLeft (spacesEtaleSetRestriction B S hS τ hτ)
          (smallEtaleComparisonRestriction B S hS U).asEquivalence.unitIso.symm ≪≫
        Functor.rightUnitor _)

/-! ### The sections of `a_*(G|_U)` -/

/-- For `a = τ ≫ f`, the sections of `a_*(G|_U)` over `V` are the sections over `V ×_Y U` of the
extension of `G`. -/
noncomputable def directImageEtaleRestrictionBaseChangeIso
    (G : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) :
    ((smallEtaleDirectImage B S hS (τ ≫ f)).obj
        ((smallEtaleSetRestriction B S hS τ hτ).obj G)).obj ≅
      (comparisonFunctor B S hS Y).op ⋙
        (((spacesBaseChange B S hS (τ ≫ f)).functor ⋙
            spacesEtalePostcomp B S hS τ hτ).op ⋙
          ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj G).obj) :=
  Functor.isoWhiskerLeft (comparisonFunctor B S hS Y).op
    (Functor.isoWhiskerLeft (spacesBaseChange B S hS (τ ≫ f)).functor.op
      ((sheafToPresheaf (SpacesEtale.topology B S hS U) (Type u)).mapIso
        ((spacesEtaleExtensionRestrictionIso B S hS τ hτ).app G)))

/-- For `a = τ ≫ f`, the sections of `a_*(G|_U)` over `V` are the sections over the product `U ⨯ (V
×_Y X)` of the extension of `G`. -/
noncomputable def directImageEtaleRestrictionSectionsIso
    (G : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) :
    ((smallEtaleDirectImage B S hS (τ ≫ f)).obj
        ((smallEtaleSetRestriction B S hS τ hτ).obj G)).obj ≅
      (chartBaseChangeFunctor B S hS f).op ⋙
        ((prod.functor.obj (etaleOverObj B S hS τ hτ)).op ⋙
          ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj G).obj) :=
  directImageEtaleRestrictionBaseChangeIso B S hS τ hτ f G ≪≫
    Functor.isoWhiskerLeft (comparisonFunctor B S hS Y).op
      (postcompBaseChangeCompSectionsIso B S hS τ hτ f
        ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj G).obj)

/-! ### The two parallel arrows in the `a_*`/`b_*` spelling -/

/-- For `θ : R ⟶ U` with `θ ≫ τ = ρ`, the arrow `(τ ≫ f)_*(G|_U) ⟶ (ρ ≫ f)_*(G|_R)` given on
sections by the restriction along `V ×_Y R ⟶ V ×_Y U`. -/
noncomputable def directImageEtaleRestrictionParallel
    (G : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) :
    ((smallEtaleDirectImage B S hS (τ ≫ f)).obj
        ((smallEtaleSetRestriction B S hS τ hτ).obj G)).obj ⟶
      ((smallEtaleDirectImage B S hS (ρ ≫ f)).obj
        ((smallEtaleSetRestriction B S hS ρ hρ).obj G)).obj :=
  (directImageEtaleRestrictionBaseChangeIso B S hS τ hτ f G).hom ≫
    Functor.whiskerLeft (comparisonFunctor B S hS Y).op
      (Functor.whiskerRight
        (NatTrans.op (postcompBaseChangeCompOverMapNat B S hS τ hτ hρ θ hθ f))
        ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj G).obj) ≫
    (directImageEtaleRestrictionBaseChangeIso B S hS ρ hρ f G).inv

/-- On sections over `V`, the arrow `(τ ≫ f)_*(G|_U) ⟶ (ρ ≫ f)_*(G|_R)` is the restriction along the
morphism `R ⨯ (V ×_Y X) ⟶ U ⨯ (V ×_Y X)` given by `θ`. -/
theorem directImageEtaleRestrictionParallel_sectionsIso
    (G : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) :
    directImageEtaleRestrictionParallel B S hS τ hτ hρ θ hθ f G ≫
        (directImageEtaleRestrictionSectionsIso B S hS ρ hρ f G).hom =
      (directImageEtaleRestrictionSectionsIso B S hS τ hτ f G).hom ≫
        Functor.whiskerLeft (chartBaseChangeFunctor B S hS f).op
          (Functor.whiskerRight
            (NatTrans.op (prod.functor.map (etaleOverMap B S hS τ hτ hρ θ hθ)))
            ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj G).obj) := by
  rw [directImageEtaleRestrictionParallel, directImageEtaleRestrictionSectionsIso,
    directImageEtaleRestrictionSectionsIso, Iso.trans_hom, Iso.trans_hom, Category.assoc,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_hom,
    postcompBaseChangeChartSectionsIso_naturality B S hS τ hτ hρ θ hθ f]

end AlgebraicGeometry.Space
