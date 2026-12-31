/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/AffineFlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UnderivedBaseChangeAffine
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.QuasiCoherent.Coherator.AffinePushforwardLeray
public import Preliminaries.MoreOnAlgebra.KFlat.RestrictFlat
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion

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

be a cartesian square of schemes with `f` affine, and let `C` be a K-flat complex of quasi-coherent
`𝒪_X`-modules such that `Lg^*(f_*C) ⟶ g^*(f_*C)` is invertible.  Then the derived base change map
`Lg^*Rf_*C ⟶ Rf'_*L(g')^*C` of [Stacks, Tag 08HY] is an isomorphism.

## Main results

* `DCAG.Cohomology.DerivedBaseChange.isIso_derivedBaseChangeMap_Qh_of_isIso_comparison`: the
  statement above.
* `DCAG.Cohomology.DerivedBaseChange.isIso_derivedBaseChangeMap_of_iso`: invertibility of the
  derived base change map is invariant under isomorphism.

## References

* [Stacks Project, Tag 08HY](https://stacks.math.columbia.edu/tag/08HY)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open RingedSpaceModuleAdjunction DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

namespace DCAG.Cohomology.DerivedBaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard

/-- If two threefold composites agree and all factors but the middle one of the first are
invertible, then so is that one. -/
private theorem isIso_of_comp₃_eq_comp₃ {C : Type*} [Category* C] {P Q R T Q' R' : C} {a : P ⟶ Q}
    {b : Q ⟶ R} {c : R ⟶ T} {a' : P ⟶ Q'} {b' : Q' ⟶ R'} {c' : R' ⟶ T}
    (h : a ≫ b ≫ c = a' ≫ b' ≫ c') (ha : IsIso a) (hc : IsIso c) (ha' : IsIso a')
    (hb' : IsIso b') (hc' : IsIso c') : IsIso b := by
  have : IsIso (a ≫ b ≫ c) := by
    rw [h]
    infer_instance
  have : IsIso (b ≫ c) := IsIso.of_isIso_comp_left a (b ≫ c)
  exact IsIso.of_isIso_comp_right b c

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X}

/-- **The derived base change map at a K-flat complex `C` of quasi-coherent modules**, for a
cartesian square with `f` affine, is an isomorphism if the comparison `Lg^*(f_*C) ⟶ g^*(f_*C)` is.
-/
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
    isIso_derivedPushforwardUnit_app_of_isAffineHom f' _ fun n ↦
      @AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback _ _ g' (C.X n) (hC n)
  exact isIso_of_comp₃_eq_comp₃ hG (Functor.map_isIso _ _) (Functor.map_isIso _ _) h₃
    (Functor.map_isIso _ _) h₅

/-- If the derived base change map is invertible at `K`, then it is so at every object isomorphic to
`K`. -/
theorem isIso_derivedBaseChangeMap_of_iso {X' X S' S : RingedSpace.{u, u}} (g' : X' ⟶ X)
    (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S) (sq : g' ≫ f = f' ≫ g)
    {K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))} (e : K ≅ L)
    (h : IsIso (derivedBaseChangeMap g' f' f g sq K)) :
    IsIso (derivedBaseChangeMap g' f' f g sq L) := by
  have : IsIso ((derivedPullback g).map ((derivedPushforward f).map e.hom) ≫
      derivedBaseChangeMap g' f' f g sq L) := by
    rw [derivedBaseChangeMap_naturality g' f' f g sq e.hom]
    infer_instance
  exact (isIso_comp_left_iff _ _).1 this

end DCAG.Cohomology.DerivedBaseChange
