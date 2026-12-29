/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/AffineFlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UnderivedBaseChangeAffine
public import Preliminaries.DerivedCategories.QuasiCoherent.Coherator.AffinePushforwardLeray
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalenceStandard
public import Preliminaries.CohomologyOfSheaves.KFlat.TildeStalkKFlat
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
public import Preliminaries.MoreOnAlgebra.KFlat.RestrictFlat
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove

/-!
# The derived base change map on a K-flat complex of quasi-coherent modules

Let

```
X' --g'--> X
|          |
f'         f
v          v
S' --g---> S
```

be a cartesian square of schemes with `f` affine, and let `C` be a complex of quasi-coherent
`𝒪_X`-modules which is K-flat and whose direct image `f_*C` is K-flat.  Then the derived base
change map `Lg^*Rf_*C ⟶ Rf'_*L(g')^*C` of Stacks 08HY is an isomorphism: both derived pullbacks
are computed degreewise, both derived direct images are computed degreewise (Stacks 0G9N for an
affine morphism), and the degreewise base change morphism is invertible (Stacks 02KG).

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
* [Stacks Project, Tag 08HY](https://stacks.math.columbia.edu/tag/08HY)
* [Stacks Project, Tag 0G9N](https://stacks.math.columbia.edu/tag/0G9N)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open RingedSpaceModuleAdjunction DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

namespace DCAG.Cohomology.DerivedBaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard

/-- The middle factor of a threefold composite is invertible as soon as the composite and the two
outer factors are. -/
theorem isIso_of_isIso_comp₃ {C : Type*} [Category C] {P Q R T : C} {a : P ⟶ Q} {b : Q ⟶ R}
    {c : R ⟶ T} (h : IsIso (a ≫ b ≫ c)) (ha : IsIso a) (hc : IsIso c) : IsIso b := by
  have : IsIso (b ≫ c) := IsIso.of_isIso_comp_left a (b ≫ c)
  exact IsIso.of_isIso_comp_right b c

/-- The second factor of a composite is invertible as soon as the composite and the first factor
are. -/
theorem isIso_right_of_isIso_comp {C : Type*} [Category C] {P Q R : C} {a : P ⟶ Q} {b : Q ⟶ R}
    (h : IsIso (a ≫ b)) (ha : IsIso a) : IsIso b :=
  IsIso.of_isIso_comp_left a b

/-- The first factor of a composite is invertible as soon as the composite and the second factor
are. -/
theorem isIso_left_of_isIso_comp {C : Type*} [Category C] {P Q R : C} {a : P ⟶ Q} {b : Q ⟶ R}
    (h : IsIso (a ≫ b)) (hb : IsIso b) : IsIso a :=
  IsIso.of_isIso_comp_right a b

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X}

/-- **The derived base change map at a K-flat complex of quasi-coherent modules**, for a cartesian
square with affine right-hand morphism, is an isomorphism as soon as the comparison of the derived
pullback with the degreewise pullback is invertible at the direct image of the complex. -/
theorem isIso_derivedBaseChangeMap_Qh_of_isIso_comparison (sq : IsPullback g' f' f g)
    [IsAffineHom f]
    (C : CochainComplex (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) ℤ)
    (hC : ∀ n, (C.X n).IsQuasicoherent)
    (hK : DCAG.Cohomology.KFlatDerivedPullback.KFlatComplex X.toRingedSpace C)
    (h₃ : IsIso ((derivedPullbackComparison g.toLRSHom.toShHom).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
        (((modulePushforward f.toLRSHom.toShHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj C)))) :
    IsIso (derivedBaseChangeMap g'.toLRSHom.toShHom f'.toLRSHom.toShHom f.toLRSHom.toShHom
      g.toLRSHom.toShHom (comp_toShHom_of_comm sq.w)
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj C))) := by
  have hf' : IsAffineHom f' := MorphismProperty.IsStableUnderBaseChange.of_isPullback sq
    inferInstance
  have hG := derivedBaseChangeMap_Qh_comparison g'.toLRSHom.toShHom f'.toLRSHom.toShHom
    f.toLRSHom.toShHom g.toLRSHom.toShHom (comp_toShHom_of_comm sq.w)
    ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj C)
  have h₁ : IsIso ((derivedPushforwardUnit f.toLRSHom.toShHom).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj C)) :=
    isIso_derivedPushforwardUnit_app_of_isAffineHom f C hC
  have h₂ : IsIso ((derivedPullbackComparison g'.toLRSHom.toShHom).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj C)) :=
    DCAG.Cohomology.KFlatDerivedPullback.isIso_derivedPullbackComparison_app_of_kFlat
      g'.toLRSHom.toShHom C hK
  have h₄ := isIso_underivedBaseChangeSquare_app_quotient sq C hC
  have h₅ : IsIso ((derivedPushforwardUnit f'.toLRSHom.toShHom).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
        (((modulePullback g'.toLRSHom.toShHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj C))) :=
    isIso_derivedPushforwardUnit_app_of_isAffineHom f' _ fun n =>
      @DCAG.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback _ _ g' (C.X n) (hC n)
  have hR : IsIso ((derivedPullbackComparison g.toLRSHom.toShHom).app
        (((modulePushforward f.toLRSHom.toShHom).mapHomotopyCategory (ComplexShape.up ℤ)).obj
          ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj C)) ≫
      DerivedCategory.Qh.map ((underivedBaseChangeSquare g'.toLRSHom.toShHom
        f'.toLRSHom.toShHom f.toLRSHom.toShHom g.toLRSHom.toShHom
        (comp_toShHom_of_comm sq.w)).app
          ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj C)) ≫
      (derivedPushforwardUnit f'.toLRSHom.toShHom).app
        (((modulePullback g'.toLRSHom.toShHom).mapHomotopyCategory (ComplexShape.up ℤ)).obj
          ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj C))) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ h₃ (@IsIso.comp_isIso _ _ _ _ _ _ _
      (Functor.map_isIso DerivedCategory.Qh _) h₅)
  rw [← hG] at hR
  have hA : IsIso ((derivedPullback g.toLRSHom.toShHom).map
      ((derivedPushforwardUnit f.toLRSHom.toShHom).app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj C))) := Functor.map_isIso _ _
  have hB : IsIso ((derivedPushforward f'.toLRSHom.toShHom).map
      ((derivedPullbackComparison g'.toLRSHom.toShHom).app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj C))) := Functor.map_isIso _ _
  exact isIso_of_isIso_comp₃ hR hA hB

/-- Invertibility of the derived base change map transports along an isomorphism of objects. -/
theorem isIso_derivedBaseChangeMap_of_iso {X' X S' S : RingedSpace.{u, u}} (g' : X' ⟶ X)
    (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S) (sq : g' ≫ f = f' ≫ g)
    {K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))} (e : K ≅ L)
    (h : IsIso (derivedBaseChangeMap g' f' f g sq K)) :
    IsIso (derivedBaseChangeMap g' f' f g sq L) := by
  have hn := derivedBaseChangeMap_naturality g' f' f g sq e.hom
  have : IsIso ((derivedPullback g).map ((derivedPushforward f).map e.hom) ≫
      derivedBaseChangeMap g' f' f g sq L) := by
    rw [hn]
    infer_instance
  exact isIso_right_of_isIso_comp this inferInstance

end DCAG.Cohomology.DerivedBaseChange
