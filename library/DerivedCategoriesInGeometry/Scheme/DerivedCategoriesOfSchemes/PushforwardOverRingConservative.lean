/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedAffineMorphism/PushforwardOverRingConservative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPushforwardOverPushforwardRing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ReflectsIsomorphismsAffineHom

/-!
# Vanishing for the derived direct image over `f_* 𝒪_X` and for `Rf_*`

Let `f : X ⟶ S` be a morphism of schemes and `Φ : D(𝒪_X) ⥤ D(f_* 𝒪_X)` the derived direct image over
`f_* 𝒪_X`. Restriction of scalars along `𝒪_S ⟶ f_* 𝒪_X` is exact and does not change the underlying
sheaf of abelian groups. Hence `H^i(ΦE) = 0` if and only if `H^i(Rf_*E) = 0`. For an affine morphism
and `E` with quasi-coherent cohomology this holds if and only if `H^i(E) = 0`. So `Φ` reflects zero
objects among those with quasi-coherent cohomology, a step in the proof that it is an equivalence
onto `D_QCoh(f_* 𝒪_X)` ([Stacks, Tag 0AVW]).

## Main results

* `isZero_scalarRestriction_obj_iff` — a sheaf of `f_* 𝒪_X`-modules is zero exactly when its
  scalar restriction is.
* `isZero_homologyFunctor_derivedPushforwardOverRing_iff` — `H^i(ΦE) = 0` exactly when
  `H^i(Rf_*E) = 0`.

## References

* [Stacks, Tag 0AVW](https://stacks.math.columbia.edu/tag/0AVW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe w u

namespace DCAG.AlgebraicGeometry.DerivedAffinePushforward

open DCAG.AlgebraicGeometry.AffineQcohPushforward

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-! ### Restriction of scalars is faithful -/

/-- Restriction of scalars along `𝒪_S ⟶ f_* 𝒪_X` is faithful. -/
instance scalarRestriction_faithful : (scalarRestriction f).Faithful :=
  Functor.Faithful.of_comp_eq (F := scalarRestriction f)
    (G := SheafOfModules.toSheaf.{u} S.ringCatSheaf)
    (H := SheafOfModules.toSheaf.{u} (pushforwardRing f.base X.ringCatSheaf))
    (DCAG.AlgebraicGeometry.RestrictScalarsColimits.restrictScalars_comp_toSheaf.{u}
      f.toRingCatSheafHom)

/-- A sheaf of `f_* 𝒪_X`-modules is zero if and only if it is zero as an `𝒪_S`-module. -/
theorem isZero_scalarRestriction_obj_iff
    (M : SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf)) :
    IsZero ((scalarRestriction f).obj M) ↔ IsZero M := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero,
    ← (scalarRestriction f).map_id M, CategoryTheory.Functor.map_eq_zero_iff]

/-! ### The cohomology sheaves of `Φ` and `Rf_*` -/

section Derived

variable [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} S.ringCatSheaf)]

/-- For `E` in `D(𝒪_X)`, `H^i(ΦE) = 0` if and only if `H^i(Rf_*E) = 0`. -/
theorem isZero_homologyFunctor_derivedPushforwardOverRing_iff
    (E : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf)) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf)) i).obj
        ((derivedPushforwardOverRing.{w} f).obj E)) ↔
      IsZero ((DerivedCategory.homologyFunctor (SheafOfModules.{u} S.ringCatSheaf) i).obj
        ((AlgebraicGeometry.AnyModel.derivedPushforward.{w} f).obj E)) :=
  (isZero_scalarRestriction_obj_iff f _).symm.trans
    (Iso.isZero_iff
      ((((scalarRestriction f).mapDerivedCategoryCompHomologyFunctorIso i).app
            ((derivedPushforwardOverRing.{w} f).obj E)).symm ≪≫
        (DerivedCategory.homologyFunctor (SheafOfModules.{u} S.ringCatSheaf) i).mapIso
          ((derivedPushforwardOverRingCompRestrictScalarsIso.{w} f).app E).symm))

/-- For an affine morphism and `E` with quasi-coherent cohomology, `H^i(ΦE)` vanishes if and only if
`H^i(E)` does. -/
theorem isZero_homologyFunctor_derivedPushforwardOverRing_iff_of_isAffineHom
    [IsAffineHom f] (E : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf))
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} X.ringCatSheaf) i).obj E).IsQuasicoherent) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf)) i).obj
        ((derivedPushforwardOverRing.{w} f).obj E)) ↔
      IsZero ((DerivedCategory.homologyFunctor (SheafOfModules.{u} X.ringCatSheaf) i).obj E) :=
  (isZero_homologyFunctor_derivedPushforwardOverRing_iff.{w} f E i).trans
    (AlgebraicGeometry.AnyModel.isZero_homologyFunctor_derivedPushforward_iff_of_isAffineHom.{w}
      f E hcoh i)

end Derived

end DCAG.AlgebraicGeometry.DerivedAffinePushforward
