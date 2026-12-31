/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/CartesianObjects.lean
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/
PullbackPreservesQuasiCoherent.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/
PullbackQuasiCoherentBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.QuasiCoherentObjects
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorUniverse

/-!
# Derived base change along the restriction maps of a presheaf of commutative rings

## Main definitions

* `DCAG.ModulesOnACategory.dBaseChange`: the derived base change `- ⊗^L_R S` along a homomorphism of
  commutative rings.
* `DCAG.ModulesOnACategory.dBaseChangeAdj`: it is left adjoint to the derived restriction of
  scalars.
* `DCAG.ModulesOnACategory.baseChangeDataOfComm`: the derived base changes along the restriction
  maps of a presheaf of commutative rings.

## References

* [Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
* [Stacks Project, Tag 0GYV](https://stacks.math.columbia.edu/tag/0GYV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars
open DCAG.DerivedCategoryComparisons (mapDerivedCategoryIsoOfNatIso mapDerivedCategoryCompIso)
open DCAG.ModulesOnACategory.QuasiCoherentEquivalence

universe r v u t w

namespace DCAG.ModulesOnACategory

attribute [local instance] HasDerivedCategory.standard

/-- The structure of a commutative ring on a ring object with commutative multiplication. -/
abbrev commRingOfComm (R : RingCat.{r}) (hR : ∀ x y : R, x * y = y * x) : CommRing R :=
  { (inferInstance : Ring R) with mul_comm := hR }

section Restriction

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ RingCat.{r})

/-- The derived restriction of scalars along a composite is the composite of the derived
restrictions. -/
def dRestrictCompIso {U V W : Cᵒᵖ} (a : W ⟶ V) (b : V ⟶ U) :
    DRestrict.{w} O b ⋙ DRestrict.{w} O a ≅ DRestrict.{w} O (a ≫ b) :=
  (mapDerivedCategoryCompIso (ModuleCat.restrictScalars.{max u v r w} (O.map b).hom)
      (ModuleCat.restrictScalars.{max u v r w} (O.map a).hom)).symm ≪≫
    (mapDerivedCategoryIsoOfNatIso _ _
      (ModuleCat.restrictScalarsComp'.{max u v r w} (O.map a).hom (O.map b).hom
        (O.map (a ≫ b)).hom (by rw [O.map_comp]; rfl))).symm

end Restriction

/-- Restriction of scalars preserves finite limits. -/
instance restrictScalarsPreservesFiniteLimits {R S : RingCat.{r}} (ψ : R ⟶ S) :
    PreservesFiniteLimits (ModuleCat.restrictScalars.{t} ψ.hom) := by
  constructor; intro J _ _; constructor; intro F; infer_instance

/-- Restriction of scalars preserves finite colimits. -/
instance restrictScalarsPreservesFiniteColimits {R S : RingCat.{r}} (ψ : R ⟶ S) :
    PreservesFiniteColimits (ModuleCat.restrictScalars.{t} ψ.hom) := by
  constructor; intro J _ _; constructor; intro F; infer_instance

/-- The derived restriction of scalars `D(S) ⥤ D(R)` along `ψ : R ⟶ S`. -/
abbrev dRestrictScalars {R S : RingCat.{r}} (ψ : R ⟶ S) :
    DerivedCategory (ModuleCat.{t} S) ⥤ DerivedCategory (ModuleCat.{t} R) :=
  (ModuleCat.restrictScalars.{t} ψ.hom).mapDerivedCategory

section Rings

variable {R S : RingCat.{r}} (ψ : R ⟶ S) (hR : ∀ x y : R, x * y = y * x)
  (hS : ∀ x y : S, x * y = y * x)

/-- The derived base change `- ⊗^L_R S : D(R) ⥤ D(S)` along `ψ : R ⟶ S`, for commutative rings. -/
def dBaseChange :
    DerivedCategory (ModuleCat.{max t r} R) ⥤ DerivedCategory (ModuleCat.{max t r} S) :=
  let := commRingOfComm R hR
  let := commRingOfComm S hS
  (totalDerivedExtensionScalars.{r, r, t} ψ.hom).functor

/-- Derived base change is left adjoint to the derived restriction of scalars. -/
def dBaseChangeAdj : dBaseChange.{r, t} ψ hR hS ⊣ dRestrictScalars.{r, max t r} ψ := by
  let := commRingOfComm R hR
  let := commRingOfComm S hS
  have : Functor.IsLeftDerivedFunctor
      (totalDerivedExtensionScalars.{r, r, t} ψ.hom).functor
      (show DerivedCategory.Q ⋙ (totalDerivedExtensionScalars.{r, r, t} ψ.hom).functor ⟶
          (ModuleCat.extendScalars ψ.hom).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
            DerivedCategory.Q from
        (totalDerivedExtensionScalars.{r, r, t} ψ.hom).comparison)
      (HomologicalComplex.quasiIso (ModuleCat.{max t r} R) (ComplexShape.up ℤ)) :=
    (totalDerivedExtensionScalars.{r, r, t} ψ.hom).isLeftDerived
  exact derivedExtensionScalarsAdjunction.{r, r, t} ψ.hom
    (totalDerivedExtensionScalars.{r, r, t} ψ.hom).functor
    (totalDerivedExtensionScalars.{r, r, t} ψ.hom).comparison

end Rings

section OneSite

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ RingCat.{r})
  (hO : ∀ (U : Cᵒᵖ) (x y : O.obj U), x * y = y * x)

/-- Derived base change along the restriction maps of a presheaf of commutative rings. -/
def baseChangeDataOfComm : BaseChangeData.{w} O where
  baseChange a := dBaseChange.{r, max u v w} (O.map a) (hO _) (hO _)
  baseChangeAdj a := dBaseChangeAdj.{r, max u v w} (O.map a) (hO _) (hO _)
  baseChangeComp a b :=
    (conjugateIsoEquiv
      ((dBaseChangeAdj.{r, max u v w} (O.map a) (hO _) (hO _)).comp
        (dBaseChangeAdj.{r, max u v w} (O.map b) (hO _) (hO _)))
      (dBaseChangeAdj.{r, max u v w} (O.map (a ≫ b)) (hO _) (hO _))).symm
      (dRestrictCompIso.{r, v, u, w} O a b)

end OneSite

end DCAG.ModulesOnACategory

end
