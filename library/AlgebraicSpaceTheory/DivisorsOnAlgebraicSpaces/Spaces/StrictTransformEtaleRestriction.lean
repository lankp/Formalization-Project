/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformEtaleRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransform
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportedSectionsEtaleRestriction

/-!
# The strict transform of a module and étale restriction

Let `b : A' ⟶ A` and `f : X ⟶ A` be morphisms of algebraic spaces and `E ⊆ A'` a subspace; the
strict transform of an `𝒪_X`-module `F` is a module on `X ×_A A'` (Stacks 0862).  Let `w : U ⟶ V`,
`v' : V' ⟶ V` and `E' ⊆ V'` be a second such situation that maps to the first by `u : U ⟶ X` and
`m : V' ⟶ A'`.  If the induced `can : U ×_V V' ⟶ X ×_A A'` is étale and the points of `E'` are the
inverse image of those of `E`, then the pullback of the strict transform of `F` along `can` is the
strict transform of `u^*F`.

## Main definitions

* `AlgebraicGeometry.Space.strictTransformSheafEtaleRestrictionIso`: the isomorphism.

## Main results

* `AlgebraicGeometry.Space.exceptionalPreimageSet_eq_preimage_of_comp_eq`: the exceptional set of
  the second situation is the inverse image of that of the first.

## References

* [Stacks Project, Tag 0862](https://stacks.math.columbia.edu/tag/0862)
* [Stacks Project, Tag 0863](https://stacks.math.columbia.edu/tag/0863)
* [Stacks Project, Tag 0859](https://stacks.math.columbia.edu/tag/0859)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {A X A' U V V' : AlgebraicSpaces B S hS}

/-- If `can` commutes with `m` on the second factors and the points of `E'` are the inverse image of
the points of `E`, then the points of `U ×_V V'` over `E'` are the inverse image of the points of
`X ×_A A'` over `E`. -/
theorem exceptionalPreimageSet_eq_preimage_of_comp_eq (f : X ⟶ A) (b : A' ⟶ A)
    (E : Subfunctor A'.1)
    (w : U ⟶ V) (v' : V' ⟶ V) (E' : Subfunctor V'.1) (m : V' ⟶ A')
    (can : strictTransformPullback B S hS w v' ⟶ strictTransformPullback B S hS f b)
    (hcanB : can ≫ strictTransformPullbackToBlowUp B S hS f b =
      strictTransformPullbackToBlowUp B S hS w v' ≫ m)
    (hE : Set.range (pointsMap B S hS E'.toFunctor E'.ι) =
      pointsMap B S hS V'.1 m.hom ⁻¹' Set.range (pointsMap B S hS E.toFunctor E.ι)) :
    exceptionalPreimageSet B S hS w v' E' =
      pointsMap B S hS (strictTransformPullback B S hS w v').1 can.hom ⁻¹'
        exceptionalPreimageSet B S hS f b E := by
  rw [exceptionalPreimageSet_eq_preimage, exceptionalPreimageSet_eq_preimage, hE,
    ← Set.preimage_comp, ← Set.preimage_comp,
    ← pointsMap_comp B S hS (strictTransformPullback B S hS w v').1 can.hom
      (strictTransformPullbackToBlowUp B S hS f b).hom,
    ← pointsMap_comp B S hS (strictTransformPullback B S hS w v').1
      (strictTransformPullbackToBlowUp B S hS w v').hom m.hom]
  exact congrArg (fun g ↦ pointsMap B S hS (strictTransformPullback B S hS w v').1 g ⁻¹'
    Set.range (pointsMap B S hS E.toFunctor E.ι))
    (congrArg (fun g : strictTransformPullback B S hS w v' ⟶ A' ↦ g.hom) hcanB).symm

/-- If `can` commutes with `u` on the first factors, then the pullback along `can` of the pullback
of `F` to `X ×_A A'` is the pullback of `u^*F` to `U ×_V V'`. -/
def strictTransformInnerModulePullbackIso (f : X ⟶ A) (b : A' ⟶ A) (u : U ⟶ X) (w : U ⟶ V)
    (v' : V' ⟶ V)
    (can : strictTransformPullback B S hS w v' ⟶ strictTransformPullback B S hS f b)
    (hcanS : can ≫ strictTransformPullbackToSource B S hS f b =
      strictTransformPullbackToSource B S hS w v' ≫ u)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    (modulePullback B S hS can).obj
        ((modulePullback B S hS (strictTransformPullbackToSource B S hS f b)).obj F) ≅
      (modulePullback B S hS (strictTransformPullbackToSource B S hS w v')).obj
        ((modulePullback B S hS u).obj F) :=
  ((modulePullbackCompIso B S hS can
      (strictTransformPullbackToSource B S hS f b)).app F).trans
    ((eqToIso (congrArg (fun g : strictTransformPullback B S hS w v' ⟶ X ↦
        (modulePullback B S hS g).obj F) hcanS)).trans
      ((modulePullbackCompIso B S hS
        (strictTransformPullbackToSource B S hS w v') u).app F).symm)

/-- If `can` is étale, commutes with `u` and `m`, and the points of `E'` are the inverse image of
the points of `E`, then the pullback along `can` of the strict transform of `F` is the strict
transform of `u^*F`. -/
def strictTransformSheafEtaleRestrictionIso (f : X ⟶ A) (b : A' ⟶ A) (E : Subfunctor A'.1)
    (u : U ⟶ X) (w : U ⟶ V) (v' : V' ⟶ V) (E' : Subfunctor V'.1) (m : V' ⟶ A')
    (can : strictTransformPullback B S hS w v' ⟶ strictTransformPullback B S hS f b)
    (hcan : IsEtale B S hS can.hom)
    (hcanS : can ≫ strictTransformPullbackToSource B S hS f b =
      strictTransformPullbackToSource B S hS w v' ≫ u)
    (hcanB : can ≫ strictTransformPullbackToBlowUp B S hS f b =
      strictTransformPullbackToBlowUp B S hS w v' ≫ m)
    (hE : Set.range (pointsMap B S hS E'.toFunctor E'.ι) =
      pointsMap B S hS V'.1 m.hom ⁻¹' Set.range (pointsMap B S hS E.toFunctor E.ι))
    (F : Modules.{u, u} B S hS X.1 X.2) :
    (modulePullback B S hS can).obj (strictTransformSheaf B S hS f b E F) ≅
      strictTransformSheaf B S hS w v' E' ((modulePullback B S hS u).obj F) :=
  (modulePullbackSupportedSectionsQuotientIso B S hS can hcan
      (exceptionalPreimageSet B S hS f b E)
      ((modulePullback B S hS (strictTransformPullbackToSource B S hS f b)).obj F)).trans
    ((eqToIso (congrArg (fun T₀ : Set (points B S hS (strictTransformPullback B S hS w v').1) ↦
          cokernel (supportedSectionsSubmodule B S hS
            (strictTransformPullback B S hS w v').1
            (strictTransformPullback B S hS w v').2 T₀
            ((modulePullback B S hS can).obj
              ((modulePullback B S hS
                (strictTransformPullbackToSource B S hS f b)).obj F))).ι)
        (exceptionalPreimageSet_eq_preimage_of_comp_eq B S hS f b E w v' E' m can hcanB
          hE).symm)).trans
      (supportedSectionsQuotientMapIso B S hS (strictTransformPullback B S hS w v').1
        (strictTransformPullback B S hS w v').2 (exceptionalPreimageSet B S hS w v' E')
        (strictTransformInnerModulePullbackIso B S hS f b u w v' can hcanS F)))

end AlgebraicGeometry.Space

end
