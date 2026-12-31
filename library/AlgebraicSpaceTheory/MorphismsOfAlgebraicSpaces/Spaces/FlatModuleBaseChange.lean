/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatModuleBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleLocalRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleBaseChangeAlgebra
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackQuasicoherence
public import Preliminaries.ModulesOnSites.Sheaf.ToposInverseImageExact
public import Preliminaries.Tags.StacksAttribute

/-!
# Base change of flatness over the target

Let `X' = X ×_Y Y'` be a cartesian square of algebraic spaces and `F` an `𝒪_X`-module. If `F` is
flat over `Y`, then its pullback to `X'` is flat over `Y'`, also at a geometric point (Stacks 05VW).

## References

* [Stacks Project, Tag 05VW](https://stacks.math.columbia.edu/tag/05VW)
* [Stacks Project, Tag 05VQ](https://stacks.math.columbia.edu/tag/05VQ)
* [Stacks Project, Tag 05VU](https://stacks.math.columbia.edu/tag/05VU)
* [Stacks Project, Tag 05VV](https://stacks.math.columbia.edu/tag/05VV)
* [Stacks Project, Tag 05VX](https://stacks.math.columbia.edu/tag/05VX)
* [Stacks Project, Tag 03GA](https://stacks.math.columbia.edu/tag/03GA)
* [Stacks Project, Tag 0584](https://stacks.math.columbia.edu/tag/0584)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `T` be a ring that is flat over `A ⊗_R S` and `M` an `A`-module. If `M` is flat over `R`,
then its extension of scalars to `T` is flat over `S`. -/
private theorem flat_extendScalars_obj_of_flat_tensorProduct {R A A' T : Type u}
    [CommRing R] [CommRing A] [CommRing A'] [CommRing T] [Algebra R A] [Algebra R A']
    {γ : A →+* T} {δ : A' →+* T} (φ : A ⊗[R] A' →+* T)
    (hγ : φ.comp Algebra.TensorProduct.includeLeftRingHom = γ)
    (hδ : φ.comp Algebra.TensorProduct.includeRight.toRingHom = δ) (hφ : φ.Flat)
    (M : ModuleCat.{u} A)
    (hM : letI : Module R M := Module.compHom _ (algebraMap R A); Module.Flat R M) :
    letI : Module A' ↥((ModuleCat.extendScalars γ).obj M) := Module.compHom _ δ
    Module.Flat A' ↥((ModuleCat.extendScalars γ).obj M) := by
  let : Algebra A' (A ⊗[R] A') := Algebra.TensorProduct.rightAlgebra
  let : IsScalarTower R A' (A ⊗[R] A') := Algebra.TensorProduct.right_isScalarTower
  let : Algebra (A ⊗[R] A') T := φ.toAlgebra
  let : Algebra A T := γ.toAlgebra
  let : Algebra A' T := δ.toAlgebra
  let : IsScalarTower A (A ⊗[R] A') T := IsScalarTower.of_algebraMap_eq' hγ.symm
  let : IsScalarTower A' (A ⊗[R] A') T := IsScalarTower.of_algebraMap_eq' hδ.symm
  let : Algebra.IsPushout R A' A (A ⊗[R] A') := TensorProduct.isPushout.symm
  have : Module.Flat (A ⊗[R] A') T := hφ
  let : Module R M := Module.compHom _ (algebraMap R A)
  let : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Flat R M := hM
  exact (ModuleCat.flat_extendScalars_obj_iff _ _ _).mpr
    (Module.Flat.tensorProduct_of_isPushout R A A' (A ⊗[R] A') T M)

/-- Let `X' = X ×_Y Y'` and let `x̄'` be a geometric point of `X'` with image `x̄` in `X`. If the
`𝒪_X`-module `F` is flat over `Y` at `x̄`, then its pullback to `X'` is flat over `Y'` at `x̄'`. -/
@[stacks 05VW "part (1): the pullback of a module flat over the target at a point is flat over
  the new target at every point above it"]
theorem isFlatOverAtGeometricPoint_modulePullback
    {X Y X' Y' : AlgebraicSpaces B S hS} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (hpb : IsPullback g' f' f g) (F : Modules.{u, u} B S hS X.1 X.2)
    (x' : GeometricPoint B S hS X'.1)
    (hF : IsFlatOverAtGeometricPoint B S hS f F (geometricPointMap g'.hom x')) :
    IsFlatOverAtGeometricPoint B S hS f' ((modulePullback B S hS g').obj F) x' := by
  have h : geometricPointMap f.hom (geometricPointMap g'.hom x') =
      geometricPointMap g.hom (geometricPointMap f'.hom x') :=
    congrArg (fun k : X' ⟶ Y ↦ geometricPointMap k.hom x') hpb.w
  let : Algebra
      ↥(etaleLocalRing B S hS Y.1 (geometricPointMap f.hom (geometricPointMap g'.hom x')))
      ↥(etaleLocalRing B S hS X.1 (geometricPointMap g'.hom x')) :=
    (etaleLocalRingMap X.2 f.hom (geometricPointMap g'.hom x')).toAlgebra
  let : Algebra
      ↥(etaleLocalRing B S hS Y.1 (geometricPointMap f.hom (geometricPointMap g'.hom x')))
      ↥(etaleLocalRing B S hS Y'.1 (geometricPointMap f'.hom x')) :=
    ((eqToHom (congrArg (etaleLocalRing B S hS Y.1) h) ≫ CommRingCat.ofHom
      (etaleLocalRingMap Y'.2 g.hom (geometricPointMap f'.hom x'))).hom).toAlgebra
  obtain ⟨φ, hleft, hright, hflat⟩ :=
    cartesian_etaleStalk_tensor_flat B S hS g' f' f g hpb x'
  exact (ModuleCat.flat_iff_of_iso (etaleLocalRingMap X'.2 f'.hom x')
    (geometricModuleStalkPullbackIso B S hS g' x' F)).mpr
      (flat_extendScalars_obj_of_flat_tensorProduct φ hleft hright hflat _ hF)

/-- Let `X' = X ×_Y Y'`. If a quasi-coherent `𝒪_X`-module is flat over `Y`, then its pullback to
`X'` is flat over `Y'`. -/
@[stacks 05VW "the final assertion: the pullback of a quasi-coherent module flat over the target
  is flat over the new target"]
theorem isFlatOver_modulePullback {X Y X' Y' : AlgebraicSpaces B S hS} {g' : X' ⟶ X}
    {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (hpb : IsPullback g' f' f g)
    (F : Modules.{u, u} B S hS X.1 X.2) [F.IsQuasicoherentOnSite]
    [((modulePullback B S hS g').obj F).IsQuasicoherentOnSite]
    (hF : IsFlatOver B S hS X.2 f.hom F) :
    IsFlatOver B S hS X'.2 f'.hom ((modulePullback B S hS g').obj F) :=
  (isFlatOver_iff_forall_isFlatOverAtGeometricPoint B S hS f'
      ((modulePullback B S hS g').obj F)).mpr fun x' ↦
    isFlatOverAtGeometricPoint_modulePullback B S hS hpb F x'
      ((isFlatOver_iff_forall_isFlatOverAtGeometricPoint B S hS f F).mp hF _)

end AlgebraicGeometry.Space

end
