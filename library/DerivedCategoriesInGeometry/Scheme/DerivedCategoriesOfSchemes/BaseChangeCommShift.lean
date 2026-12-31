/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/BaseChangeCommShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Preliminaries.Categories.Adjunction.MateOfInvertibleCounit
public import Preliminaries.CohomologyOfSheaves.BaseChange.OpenImmersion
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionUnitCoherence
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionAssociativity
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationIsomorphisms
public import Preliminaries.CohomologyOfSheaves.MayerVietorisHgroup.Basic
public import Preliminaries.CohomologyOfSheaves.RelativeMayerVietoris.UnboundedDerivedPushforward
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.DerivedCategories.ComponentwiseInvertibility
public import Preliminaries.DerivedCategories.HigherDirectImage.RightDerivedPlus
public import Preliminaries.DerivedCategories.ShortComplex.MapHomologyPi
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.OpenImmersions

/-!
# The derived base change map commutes with the shift

For a commutative square of ringed spaces

```
X' --g'--> X
|          |
f'         f
v          v
S' --g---> S
```

the derived base change map `Lg^* Rf_* ⟶ Rf'_* L(g')^*` ([Stacks, Tag 08HY]) commutes with the
shifts of the four derived categories.  More generally, the mate of a natural transformation that
commutes with shifts, for adjunctions that do, commutes with shifts.

## Main results

* `DCAG.Cohomology.DerivedBaseChange.commShift_mateEquiv`: mates commute with shifts.
* `DCAG.Cohomology.DerivedBaseChange.commShift_derivedBaseChangeNatTrans`: the derived base change
  map commutes with the shift.

## Implementation notes

The commutation of `Rf_*` with the shift is `derivedPushforwardCommShift`, transported from that of
`Lf^*` along the adjunction.

## References

* [Stacks Project, Tag 08HY](https://stacks.math.columbia.edu/tag/08HY)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace DCAG.Cohomology.DerivedBaseChange

section Abstract

variable {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
  {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A] [HasShift E A] [HasShift F A]
  {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
  [G.CommShift A] [H.CommShift A] [L₁.CommShift A] [R₁.CommShift A] [L₂.CommShift A]
  [R₂.CommShift A]
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) [adj₁.CommShift A] [adj₂.CommShift A]

/-- **The mate of a natural transformation that commutes with shifts commutes with shifts.**  For
adjunctions `L₁ ⊣ R₁` and `L₂ ⊣ R₂` that commute with shifts, the mate `R₁ ⋙ G ⟶ H ⋙ R₂` of
`α : G ⋙ L₂ ⟶ L₁ ⋙ H` commutes with shifts if `α` does. -/
theorem commShift_mateEquiv (α : G ⋙ L₂ ⟶ L₁ ⋙ H) [NatTrans.CommShift α A] :
    NatTrans.CommShift (mateEquiv adj₁ adj₂ (TwoSquare.mk _ _ _ _ α)) A := by
  change NatTrans.CommShift ((R₁ ⋙ G).rightUnitor.inv ≫
            (R₁ ⋙ G).whiskerLeft adj₂.unit ≫
              (R₁.associator G (L₂ ⋙ R₂)).hom ≫
                R₁.whiskerLeft (G.associator L₂ R₂).inv ≫
                  R₁.whiskerLeft (Functor.whiskerRight α R₂) ≫
                    R₁.whiskerLeft (L₁.associator H R₂).hom ≫
                      (R₁.associator L₁ (H ⋙ R₂)).inv ≫
                        Functor.whiskerRight adj₁.counit (H ⋙ R₂) ≫ (H ⋙ R₂).leftUnitor.hom) A
  infer_instance

end Abstract

open _root_.AlgebraicGeometry DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u

attribute [local instance] HasDerivedCategory.standard derivedPushforwardCommShift

variable {X' X S' S : RingedSpace.{u, u}}
  (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S) (sq : g' ≫ f = f' ≫ g)

/-- The derived adjunction `Lf^* ⊣ Rf_*` commutes with the shift. -/
instance derivedAdjunction_commShift {Y Z : RingedSpace.{u, u}} (p : Y ⟶ Z) :
    (derivedAdjunction p).CommShift ℤ :=
  (derivedAdjunction p).commShift_of_leftAdjoint ℤ

/-- The isomorphism of the derived pullbacks along equal morphisms commutes with the shift. -/
theorem commShift_eqToHom_derivedPullback {Y Z : RingedSpace.{u, u}} {p q : Y ⟶ Z} (h : p = q) :
    NatTrans.CommShift (eqToHom (congrArg (fun k : Y ⟶ Z ↦ derivedPullback k) h)) ℤ := by
  subst h
  exact NatTrans.CommShift.id _ _

/-- The isomorphism `Lg^* ⋙ L(f')^* ≅ Lf^* ⋙ L(g')^*` of a commutative square commutes with the
shift. -/
theorem commShift_derivedPullbackSquare :
    NatTrans.CommShift ((derivedPullbackCompIsoLeft g' f' f g sq).hom ≫
      (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical g' f).inv) ℤ := by
  have := commShift_eqToHom_derivedPullback sq.symm
  dsimp only [derivedPullbackCompIsoLeft, Iso.trans_hom, eqToIso.hom]
  infer_instance

/-- **The derived base change map `Lg^* Rf_* ⟶ Rf'_* L(g')^*` commutes with the shift.** -/
instance commShift_derivedBaseChangeNatTrans :
    NatTrans.CommShift (derivedBaseChangeNatTrans g' f' f g sq) ℤ := by
  have := commShift_derivedPullbackSquare g' f' f g sq
  exact commShift_mateEquiv (derivedAdjunction f) (derivedAdjunction f')
    ((derivedPullbackCompIsoLeft g' f' f g sq).hom ≫
      (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical g' f).inv)

end DCAG.Cohomology.DerivedBaseChange

end
