/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentDerivedEtalePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedEtaleLocal

/-!
# The derived pullback along an étale morphism on `D_QCoh`

Let `f : Y ⟶ X` be an étale morphism of algebraic spaces over a scheme `S`.  The pullback of modules
along `f` is exact, and the functor that it induces on derived categories takes `D_QCoh(𝒪_X)` to
`D_QCoh(𝒪_Y)`.

## Main definitions

* `AlgebraicGeometry.Space.quasicoherentDerivedEtalePullback`: `Lf^* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`
* `AlgebraicGeometry.Space.quasicoherentDerivedEtalePullbackCompιIso`

## Main results

* `AlgebraicGeometry.Space.derivedQuasicoherent_etaleModulePullback`

## References

* [Stacks Project, Tag 08F4](https://stacks.math.columbia.edu/tag/08F4)
* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

/-- For an étale morphism `f : Y ⟶ X` of algebraic spaces, `Lf^*` takes `D_QCoh(𝒪_X)` to
`D_QCoh(𝒪_Y)`. -/
@[stacks 08F4 "for étale morphisms"]
theorem derivedQuasicoherent_etaleModulePullback (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))) E) :
    DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)))
      ((etaleModulePullback B S hS f hf).mapDerivedCategory.obj E) :=
  (derivedQuasicoherentPullback_iff B S hS f hf E).2 fun n ↦
    isQuasicoherentOnSite_etaleModulePullback B S hS f hf _ (hE n)

/-- The functor `Lf^* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` of an étale morphism `f : Y ⟶ X`. -/
@[stacks 08F4 "the functor, for étale morphisms"]
noncomputable def quasicoherentDerivedEtalePullback (f : Y ⟶ X) (hf : IsEtale B S hS f.hom) :
    QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 ⥤
      QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2 :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ (etaleModulePullback B S hS f hf).mapDerivedCategory)
    fun K ↦ derivedQuasicoherent_etaleModulePullback B S hS f hf K.obj K.property

/-- The functor `Lf^*` on `D_QCoh` is the restriction of `Lf^* : D(𝒪_X) ⥤ D(𝒪_Y)`. -/
noncomputable def quasicoherentDerivedEtalePullbackCompιIso (f : Y ⟶ X)
    (hf : IsEtale B S hS f.hom) :
    quasicoherentDerivedEtalePullback B S hS f hf ⋙
        (DerivedCategoryB.derivedCategoryB
          (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
            ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)))).ι ≅
      (DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)))).ι ⋙
        (etaleModulePullback B S hS f hf).mapDerivedCategory :=
  (DerivedCategoryB.derivedCategoryB
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))))
    |>.liftCompιIso _ _

end AlgebraicGeometry.Space
