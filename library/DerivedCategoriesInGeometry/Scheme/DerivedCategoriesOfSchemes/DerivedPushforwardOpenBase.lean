/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/DerivedPushforwardOpenBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Pushforward
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Ideals
import Preliminaries.Tags.StacksAttribute

/-!
# Derived direct image and restriction to an open of the base, for schemes

Let `f : X ⟶ S` be a morphism of schemes and `U ⊆ S` an open. The restriction of `Rf_*E` to `U` is
the derived direct image along `f⁻¹(U) ⟶ U` of the restriction of `E`, for every object `E` of
`D(𝒪_X)`. This is [Stacks, Tag 08FE] for schemes.

## Main results

* `AlgebraicGeometry.schemeDerivedPushforwardRestrictOpenIso`: [Stacks, Tag 08FE] for schemes,
  for a Cartesian square with open immersions on the vertical sides, with
  `AlgebraicGeometry.Scheme.Modules.restrictFunctor` on both restriction edges — the spelling in
  which the restriction of a complex to an open subscheme is usually met.
* `AlgebraicGeometry.schemeDerivedPushforwardRestrictOpensIso`: the same at the square of
  `AlgebraicGeometry.isPullback_morphismRestrict`, so that the two restriction edges are the
  inclusions of `U` and of `f ⁻¹ᵁ U` and no square has to be supplied.


## References

* [Stacks, Tag 08FE](https://stacks.math.columbia.edu/tag/08FE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.SchemeCohomology (hom)
open DCAG.Cohomology.PerfectComplexTriangles (mapDerivedCategoryIsoOfNatIso)

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

/-- The functor that an exact functor `G` induces on derived categories is a right derived functor
of `G`. -/
theorem _root_.CategoryTheory.Functor.isRightDerivedFunctor_mapDerivedCategoryFactorsh_inv
    {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D] [HasDerivedCategory C]
    [HasDerivedCategory D] (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] :
    G.mapDerivedCategory.IsRightDerivedFunctor G.mapDerivedCategoryFactorsh.inv
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) :=
  Functor.isRightDerivedFunctor_of_inverts _ _ G.mapDerivedCategoryFactorsh

/-- [Stacks, Tag 08FE] for schemes. For a Cartesian square of schemes
```
X' --f'--> T
|          |
g'         g
v          v
X ---f---> S
```
whose vertical sides are open immersions, the restriction to `T` of `Rf_*E` is the derived direct
image along `f'` of the restriction of `E` to `X'`. -/
@[stacks 08FE "for schemes, along an open immersion into the base"]
def schemeDerivedPushforwardRestrictOpenIso {X S X' T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
    [IsOpenImmersion g] (f' : X' ⟶ T) (g' : X' ⟶ X) (hsq : IsPullback g' f' f g)
    (E : DerivedCategory X.Modules) :
    letI : IsOpenImmersion g' := MorphismProperty.of_isPullback hsq.flip inferInstance
    (Scheme.Modules.restrictFunctor g).mapDerivedCategory.obj
        ((schemeDerivedPushforward f).obj E) ≅
      (schemeDerivedPushforward f').obj
        ((Scheme.Modules.restrictFunctor g').mapDerivedCategory.obj E) := by
  letI hg' : IsOpenImmersion g' := MorphismProperty.of_isPullback hsq.flip inferInstance
  have hli : PreservesFiniteLimits (Scheme.Modules.pullback g') :=
    pullback_preservesFiniteLimits_of_isOpenImmersion g'
  have hlj : PreservesFiniteLimits (Scheme.Modules.pullback g) :=
    pullback_preservesFiniteLimits_of_isOpenImmersion g
  have hfR : (schemeDerivedPushforward f).IsRightDerivedFunctor (schemeDerivedPushforwardUnit f)
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) := inferInstance
  have hf'R : (schemeDerivedPushforward f').IsRightDerivedFunctor (schemeDerivedPushforwardUnit f')
      (HomotopyCategory.quasiIso X'.Modules (ComplexShape.up ℤ)) := inferInstance
  let e : schemeDerivedPushforward f ⋙ (Scheme.Modules.pullback g).mapDerivedCategory ≅
      (Scheme.Modules.pullback g').mapDerivedCategory ⋙ schemeDerivedPushforward f' :=
    @DCAG.Cohomology.derivedPushforwardRestrictIso _ _ _ _
      (hom f) (hom g') (hom g) (hom f') _ _
      (isPullback_toShHom g' f' f g hsq) _ _ _ _
      (schemeDerivedPushforward f) (schemeDerivedPushforward f')
      (Scheme.Modules.pullback g').mapDerivedCategory
      (Scheme.Modules.pullback g).mapDerivedCategory
      (schemeDerivedPushforwardUnit f) (schemeDerivedPushforwardUnit f')
      (Scheme.Modules.pullback g').mapDerivedCategoryFactorsh.inv
      (Scheme.Modules.pullback g).mapDerivedCategoryFactorsh.inv
      hfR hf'R (Functor.isRightDerivedFunctor_mapDerivedCategoryFactorsh_inv _)
      (Functor.isRightDerivedFunctor_mapDerivedCategoryFactorsh_inv _)
  exact (mapDerivedCategoryIsoOfNatIso (Scheme.Modules.restrictFunctor g)
        (Scheme.Modules.pullback g) (Scheme.Modules.restrictFunctorIsoPullback g)).app _ ≪≫
    e.app E ≪≫
    (schemeDerivedPushforward f').mapIso
      ((mapDerivedCategoryIsoOfNatIso (Scheme.Modules.restrictFunctor g')
        (Scheme.Modules.pullback g') (Scheme.Modules.restrictFunctorIsoPullback g')).app E).symm

/-- [Stacks, Tag 08FE] for schemes, at an open of the base. The restriction to an open
`U ⊆ S` of `Rf_*E` is the derived direct image along `f ∣_ U : f ⁻¹ᵁ U ⟶ U` of the restriction of
`E` to `f ⁻¹ᵁ U`. -/
@[stacks 08FE "for schemes, at the restriction of f to the preimage of an open of the base"]
def schemeDerivedPushforwardRestrictOpensIso {X S : Scheme.{u}} (f : X ⟶ S) (U : S.Opens)
    (E : DerivedCategory X.Modules) :
    (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj
        ((schemeDerivedPushforward f).obj E) ≅
      (schemeDerivedPushforward (f ∣_ U)).obj
        ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).mapDerivedCategory.obj E) :=
  schemeDerivedPushforwardRestrictOpenIso f U.ι (f ∣_ U) (f ⁻¹ᵁ U).ι
    (isPullback_morphismRestrict f U).flip E

end AlgebraicGeometry
