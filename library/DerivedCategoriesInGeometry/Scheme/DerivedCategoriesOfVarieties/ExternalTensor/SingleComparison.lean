/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/ExternalTensor/SingleComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.TwistedInverseImage.QuasiCoherentPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.VectorBundleComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.TransformedDiagonal.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.TransformedDiagonal.DerivedExternalTensor
public import Preliminaries.CohomologyOfSheaves.KFlat.PullbackOnRingedSpaces
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.TensorHomAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.MoreOnAlgebra.TensorComplex.BifunctorSingleRightComplex
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.SheavesOfModules.Flat.PullbackTensorExact
public import Preliminaries.SheavesOnSpaces.RingedSpace.FlatModulePullback
public import SchemeTheory.CohomologyOfSchemes.Devissage
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.IntersectionTheory.Intersection.TorFormula.TorSheafStalk
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.BaseChange

/-!
# The derived external tensor product of two modules placed in degree zero

Let `X` and `Y` be schemes over a field `k` and `W = X ×_k Y` with projections `p` and `q`. For an
`𝒪_X`-module `ℱ` and a quasi-coherent `𝒪_Y`-module `𝒢`,
`Lp^*ℱ[0] ⊗^𝐋_{𝒪_W} Lq^*𝒢[0] ≅ (p^*ℱ ⊗_{𝒪_W} q^*𝒢)[0]`.

## Main definitions

* `AlgebraicGeometry.derivedPullbackKFlatIso`: `Lh^*(QK) ≅ Q(h^*K)` for a K-flat complex `K`.
* `AlgebraicGeometry.derivedPullbackSingleIsoOfFlat`: `Lh^*(ℳ[0]) ≅ (h^*ℳ)[0]` for a flat morphism
  of schemes `h`.
* `AlgebraicGeometry.boxTensorFunctor`: the functor `G ↦ p^*G ⊗_{𝒪_W} N`.
* `AlgebraicGeometry.derivedExternalTensorSingleIso`: the comparison
  `Lp^*ℱ[0] ⊗^𝐋 Lq^*𝒢[0] ≅ (p^*ℱ ⊗ q^*𝒢)[0]`.

## Main results

* `AlgebraicGeometry.isFlatOver_of_field`: every module on a scheme over a field is flat over the
  base.
* `AlgebraicGeometry.preservesHomology_boxTensorFunctor`: `G ↦ p^*G ⊗ N` preserves homology when `N`
  is flat over the target of `p` ([Stacks, Tag 0GMU]).

## References

* [Stacks Project, Tag 0G46](https://stacks.math.columbia.edu/tag/0G46)
* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 06YC](https://stacks.math.columbia.edu/tag/06YC)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0GMU](https://stacks.math.columbia.edu/tag/0GMU)
* [Stacks Project, Tag 01U8](https://stacks.math.columbia.edu/tag/01U8)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe w w₁ w₂ w₃ u

attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive

namespace AlgebraicGeometry

/-- The modules on a scheme, as the modules over its sheaf of rings in the tensor bifunctor. -/
abbrev TensorModules (W : Scheme.{u}) : Type (u + 1) :=
  SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf W.sheaf)

/-! ### Instances named rather than synthesized -/

-- The model of `D(𝒪_X)` for the modules on the ringed space and on the ringed site.
attribute [local instance 10000] hasDerivedCategoryRingedSpace hasDerivedCategoryTensorSite

/-- The tensor product of modules on a scheme is additive in its second variable. -/
local instance sheafTensorAdditiveScheme (W : Scheme.{u}) :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} W.sheaf).Additive :=
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive W.sheaf

/-- Tensoring with a fixed module on a scheme is additive. -/
local instance sheafTensorObjAdditiveScheme (W : Scheme.{u}) (M : W.Modules) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} W.sheaf).obj M).Additive :=
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive W.sheaf M

/-- Degreewise pullback of modules along a morphism of schemes is additive. -/
local instance modulePullbackAdditiveScheme {X Y : Scheme.{u}} (h : X ⟶ Y) :
    (modulePullback h.toLRSHom.toShHom).Additive :=
  modulePullback_additive _

/-- The total tensor complexes on a scheme exist. -/
local instance hasMapBifunctorScheme (W : Scheme.{u})
    (K L : CochainComplex (TensorModules W) ℤ) :
    HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor W.sheaf) (ComplexShape.up ℤ) :=
  DCAG.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor
    (J := Opens.grothendieckTopology W) W.sheaf K L

/-- The tensor product is additive in its first variable. -/
local instance sheafTensorFlipObjAdditive (W : Scheme.{u}) (N : TensorModules W) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} W.sheaf).flip.obj N).Additive where
  map_add {_ _ f g} := by
    have h := (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} W.sheaf).map_add (f := f)
      (g := g)
    exact congr(($h).app N)

/-- The tensor product bifunctor preserves zero morphisms. -/
local instance sheafTensorPreservesZeroScheme (W : Scheme.{u}) :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} W.sheaf).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_additive
    (F := DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} W.sheaf)

/-! ### Flatness over a field -/

/-- Every module on a scheme over a field is flat over the base.  For `f : X ⟶ Spec k` with `k` a
field, every `𝒪_X`-module is flat over `Spec k`, that is, its stalks are flat over the local rings
of `Spec k` ([Stacks, Tag 08KT]): the stalk of `Spec k` at the image of a point is a field, hence
semisimple, so every module over it is projective and therefore flat. -/
theorem isFlatOver_of_field (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (F : X.Modules) :
    AlgebraicGeometry.IsFlatOver f.toLRSHom.toShHom F := by
  intro x
  let : Field ((Spec (CommRingCat.of k)).presheaf.stalk (f.base x)) :=
    (isField_stalk_Spec_field k (f.base x)).toField
  let M := TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.val.presheaf x
  let : Module ((Spec (CommRingCat.of k)).presheaf.stalk (f.base x)) M :=
    Module.compHom M (f.toLRSHom.toShHom.hom.stalkMap x).hom
  exact inferInstanceAs
    (Module.Flat ((Spec (CommRingCat.of k)).presheaf.stalk (f.base x)) M)

/-! ### The derived pullback of a complex -/

/-- `Lh^*(QK) ≅ Q(h^*K)` for a complex `K` on which the comparison `Lh^* ⟶ h^*` ([Stacks, Tag 06YJ])
is invertible, for example a K-flat complex. -/
def derivedPullbackComplexIso {X Y : Scheme.{u}} [HasDerivedCategory.{w₁} X.Modules]
    [HasDerivedCategory.{w₂} Y.Modules] (h : X ⟶ Y) (K : CochainComplex Y.Modules ℤ)
    (hcomp : IsIso ((derivedPullbackComparison h.toLRSHom.toShHom).app
        ((HomotopyCategory.quotient Y.Modules (ComplexShape.up ℤ)).obj K))) :
    (derivedPullback h.toLRSHom.toShHom).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj
        (((modulePullback h.toLRSHom.toShHom).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  (derivedPullback h.toLRSHom.toShHom).mapIso
      ((DerivedCategory.quotientCompQhIso Y.Modules).app K).symm ≪≫
    @asIso _ _ _ _ _ hcomp ≪≫
    DerivedCategory.Qh.mapIso
      (((modulePullback h.toLRSHom.toShHom).mapHomotopyCategoryFactors
        (ComplexShape.up ℤ)).app K) ≪≫
    (DerivedCategory.quotientCompQhIso X.Modules).app _

/-- `Lh^*(QK) ≅ Q(h^*K)` for a K-flat complex `K`. -/
def derivedPullbackKFlatIso {X Y : Scheme.{u}} [HasDerivedCategory.{w₁} X.Modules]
    [HasDerivedCategory.{w₂} Y.Modules] (h : X ⟶ Y) (K : CochainComplex Y.Modules ℤ)
    (hK : DCAG.Duality.KFlatComplex K) :
    (derivedPullback h.toLRSHom.toShHom).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj
        (((modulePullback h.toLRSHom.toShHom).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  derivedPullbackComplexIso h K
    (DCAG.Cohomology.KFlatDerivedPullback.isIso_derivedPullbackComparison_app_of_kFlat
      h.toLRSHom.toShHom K hK)

/-- The chosen K-flat resolution of `ℱ[0]` is `ℱ[0]` in the derived category: its augmentation is a
quasi-isomorphism ([Stacks, Tag 06YS]), hence invertible after `Q`. -/
def flatResQIso (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules] (F : X.Modules) :
    DerivedCategory.Q.obj (TorFormula.flatRes X F) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj F :=
  haveI : IsIso (DerivedCategory.Q.map (TorFormula.flatResHom X F)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := X.Modules) _).2 inferInstance
  asIso (DerivedCategory.Q.map (TorFormula.flatResHom X F)) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ X.Modules 0).app F).symm

/-- A flat morphism of schemes is flat as a morphism of ringed spaces: both predicates are
flatness of every stalk map. -/
theorem isFlat_of_flat {X Y : Scheme.{u}} (h : X ⟶ Y) [Flat h] :
    AlgebraicGeometry.IsFlat h.toLRSHom.toShHom :=
  fun x ↦ (Flat.iff_flat_stalkMap h).mp inferInstance x

/-- Degreewise pullback along a flat morphism carries quasi-isomorphisms to
quasi-isomorphisms, because it preserves homology. -/
theorem quasiIso_mapHomologicalComplex_of_flat {X Y : Scheme.{u}} (h : X ⟶ Y) [Flat h]
    {K L : CochainComplex Y.Modules ℤ} (φ : K ⟶ L) [QuasiIso φ] :
    QuasiIso (((modulePullback h.toLRSHom.toShHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).map φ) :=
  @HomologicalComplex.quasiIso_map_of_preservesHomology _ _ _ _ _ _ _ _ _ _
    φ (modulePullback h.toLRSHom.toShHom) (modulePullbackAdditiveScheme h)
    (preservesHomology_modulePullback_of_isFlat _ (isFlat_of_flat h)) _ _ _ _ inferInstance

/-- `Lh^*(ℳ[0]) ≅ (h^*ℳ)[0]` for a flat morphism of schemes.  The chosen K-flat resolution
of `ℳ[0]` computes the derived pullback, and its degreewise pullback is still a resolution of
`(h^*ℳ)[0]` because `h^*` is exact. -/
def derivedPullbackSingleIsoOfFlat {X Y : Scheme.{u}} [HasDerivedCategory.{w₁} X.Modules]
    [HasDerivedCategory.{w₂} Y.Modules] (h : X ⟶ Y) [Flat h] (M : Y.Modules) :
    (derivedPullback h.toLRSHom.toShHom).obj
        ((DerivedCategory.singleFunctor Y.Modules 0).obj M) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj ((Scheme.Modules.pullback h).obj M) :=
  letI hq := quasiIso_mapHomologicalComplex_of_flat h (TorFormula.flatResHom Y M)
  (derivedPullback h.toLRSHom.toShHom).mapIso (flatResQIso Y M).symm ≪≫
    derivedPullbackKFlatIso h (TorFormula.flatRes Y M) (TorFormula.flatRes_kFlat Y M) ≪≫
    @asIso _ _ _ _ (DerivedCategory.Q.map
      (((modulePullback h.toLRSHom.toShHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (TorFormula.flatResHom Y M)))
      ((DerivedCategory.isIso_Q_map_iff_quasiIso (C := X.Modules) _).2 hq) ≪≫
    DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
      (modulePullback h.toLRSHom.toShHom) (ComplexShape.up ℤ) 0).app M) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ X.Modules 0).app _).symm

/-! ### The functor `G ↦ p^*G ⊗ N` -/

/-- The functor `G ↦ p^*G ⊗_{𝒪_W} N` from `𝒪_Z`-modules to `𝒪_W`-modules, for `p : W ⟶ Z` and `N` an
`𝒪_W`-module. -/
def boxTensorFunctor {W Z : Scheme.{u}} (p : W ⟶ Z) (N : TensorModules W) :
    TensorModules Z ⥤ TensorModules W :=
  modulePullback p.toLRSHom.toShHom ⋙
    (DCAG.SheafOfModules.Tensor.sheafTensor W.sheaf).flip.obj N

/-- Pullback of modules along `p` is additive. -/
local instance modulePullbackAdditiveRingSheaf {W Z : Scheme.{u}} (p : W ⟶ Z) :
    (modulePullback p.toLRSHom.toShHom :
      TensorModules Z ⥤ TensorModules W).Additive :=
  modulePullback_additive _

/-- `G ↦ p^*G ⊗ N` is additive. -/
local instance boxTensorFunctorAdditive {W Z : Scheme.{u}} (p : W ⟶ Z) (N : TensorModules W) :
    (boxTensorFunctor p N).Additive :=
  @Functor.instAdditiveComp _ _ _ _ _ _
    (modulePullback p.toLRSHom.toShHom : TensorModules Z ⥤ TensorModules W)
    (modulePullbackAdditiveRingSheaf p) _ _ _
    ((DCAG.SheafOfModules.Tensor.sheafTensor W.sheaf).flip.obj N)
    (sheafTensorFlipObjAdditive W N)

/-- `G ↦ p^*G ⊗ N` is the functor `DCAG.SheafOfModules.pullbackTensorFunctor`. -/
def boxTensorFunctorIso {W Z : Scheme.{u}} (p : W ⟶ Z) (N : TensorModules W) :
    boxTensorFunctor p N ≅ DCAG.SheafOfModules.pullbackTensorFunctor p.toLRSHom.toShHom N :=
  Iso.refl _

/-- `G ↦ p^*G ⊗ N` preserves homology when `N` is flat over `Z`. -/
theorem preservesHomology_boxTensorFunctor {W Z : Scheme.{u}} (p : W ⟶ Z)
    (N : TensorModules W)
    (hN : AlgebraicGeometry.IsFlatOver p.toLRSHom.toShHom N) :
    (boxTensorFunctor p N).PreservesHomology := by
  have hE := (exactFunctor_iff
      (DCAG.SheafOfModules.pullbackTensorFunctor p.toLRSHom.toShHom N)).mp
    (DCAG.SheafOfModules.pullbackTensorFunctor_exact p.toLRSHom.toShHom N hN)
  have h3 : PreservesFiniteLimits (boxTensorFunctor p N) :=
    @preservesFiniteLimits_of_natIso _ _ _ _ _ _ (boxTensorFunctorIso p N).symm hE.1
  have h4 : PreservesFiniteColimits (boxTensorFunctor p N) :=
    @preservesFiniteColimits_of_natIso _ _ _ _ _ _ (boxTensorFunctorIso p N).symm hE.2
  exact @Functor.preservesHomologyOfExact _ _ _ _ _ _ (boxTensorFunctor p N) _ h3 h4

/-! ### The comparison -/

/-- The chosen K-flat resolution of `F[0]`, pulled back along `p`. -/
abbrev pulledBackFlatRes {W X : Scheme.{u}} (p : W ⟶ X) (F : X.Modules) :
    CochainComplex (TensorModules W) ℤ :=
  ((modulePullback p.toLRSHom.toShHom).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (TorFormula.flatRes X F)

/-- The pulled-back resolution is K-flat, by `DCAG.SheafOfModules.KFlatPullback.kFlat_pullback`. -/
theorem kFlat_pulledBackFlatRes {W X : Scheme.{u}} (p : W ⟶ X) (F : X.Modules) :
    DCAG.Duality.KFlatComplex (pulledBackFlatRes p F) :=
  DCAG.SheafOfModules.KFlatPullback.kFlat_pullback p.toLRSHom.toShHom _
    (TorFormula.flatRes_kFlat X F)

/-- `Lp^*(ℱ[0]) ≅ Q(p^*K)` for the chosen K-flat resolution `K` of `ℱ[0]`: the resolution
computes `ℱ[0]` in the derived category, and being K-flat it computes the derived pullback. -/
def derivedPullbackSingleFlatResIso {W X : Scheme.{u}} [HasDerivedCategory.{w₁} W.Modules]
    [HasDerivedCategory.{w₂} X.Modules] (p : W ⟶ X) (F : X.Modules) :
    (derivedPullback p.toLRSHom.toShHom).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj F) ≅
      DerivedCategory.Q.obj (pulledBackFlatRes p F) :=
  (derivedPullback p.toLRSHom.toShHom).mapIso (flatResQIso X F).symm ≪≫
    derivedPullbackKFlatIso p (TorFormula.flatRes X F) (TorFormula.flatRes_kFlat X F)

/-- `Tot(p^*K ⊗ N[0])` is `G ↦ p^*G ⊗ N` applied degreewise to `K`.  The second factor is
concentrated in degree zero, so the total complex of the tensor double complex has one summand
in each degree. -/
def boxTotalSingleIso {W X : Scheme.{u}} (p : W ⟶ X) (F : X.Modules) (N : TensorModules W) :
    HomologicalComplex.mapBifunctor (pulledBackFlatRes p F)
        ((CochainComplex.singleFunctor (TensorModules W) 0).obj N)
        (DCAG.SheafOfModules.Tensor.sheafTensor W.sheaf) (ComplexShape.up ℤ) ≅
      ((boxTensorFunctor p N).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (TorFormula.flatRes X F) :=
  HomologicalComplex.mapBifunctorSingleRightIso
    (DCAG.SheafOfModules.Tensor.sheafTensor W.sheaf) (pulledBackFlatRes p F) N

/-- For two schemes over a field and `𝒢` quasi-coherent, the augmentation of the K-flat resolution
of `ℱ[0]` stays a quasi-isomorphism after the functor `F ↦ p^*F ⊗ q^*𝒢`. -/
theorem quasiIso_map_boxTensorFunctor_flatResHom (k : Type u) [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k)) (F : X.Modules) (G : Y.Modules)
    [G.IsQuasicoherent] :
    letI N : TensorModules (pullback f g) :=
      (Scheme.Modules.pullback (pullback.snd f g)).obj G
    QuasiIso (((boxTensorFunctor (pullback.fst f g) N).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (TorFormula.flatResHom X F)) := by
  have hGqc : SheafOfModules.IsQuasicoherent (R := structureSheafRing Y.toRingedSpace) G :=
    inferInstanceAs (SheafOfModules.IsQuasicoherent (R := Y.ringCatSheaf) G)
  have hPH := preservesHomology_boxTensorFunctor (pullback.fst f g)
    ((Scheme.Modules.pullback (pullback.snd f g)).obj G)
    (@modulePullback_isFlatOver _ _ _ _ _ _ _ _ (IsPullback.of_hasPullback f g).flip G hGqc
      (isFlatOver_of_field k g G))
  exact @HomologicalComplex.quasiIso_map_of_preservesHomology _ _ _ _ _ _ _ _ _ _
    (TorFormula.flatResHom X F) (boxTensorFunctor (pullback.fst f g) _)
    (boxTensorFunctorAdditive (pullback.fst f g) _) hPH _ _ _ _ inferInstance

/-- `Lp^*ℱ[0] ⊗^𝐋_{𝒪_W} Lq^*𝒢[0] ≅ (p^*ℱ ⊗_{𝒪_W} q^*𝒢)[0]`, for two schemes over a field
and `𝒢` quasi-coherent: the derived external tensor product of two modules placed in degree zero
is their external tensor product placed in degree zero. -/
def derivedExternalTensorSingleIso (k : Type u) [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} Y.Modules]
    [HasDerivedCategory.{w₃} (pullback f g).Modules] (F : X.Modules) (G : Y.Modules)
    [G.IsQuasicoherent] :
    derivedExternalTensorAt f g ((DerivedCategory.singleFunctor X.Modules 0).obj F)
        ((DerivedCategory.singleFunctor Y.Modules 0).obj G) ≅
      (DerivedCategory.singleFunctor (pullback f g).Modules 0).obj
        (externalTensorProduct f g F G) :=
  letI N : TensorModules (pullback f g) :=
    (Scheme.Modules.pullback (pullback.snd f g)).obj G
  ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor (pullback f g).sheaf).mapIso
      (derivedPullbackSingleFlatResIso (pullback.fst f g) F)).app _ ≪≫
    ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
        (pullback f g).sheaf).obj _).mapIso
      (derivedPullbackSingleIsoOfFlat (pullback.snd f g) G ≪≫
        (DerivedCategory.singleFunctorIsoCompQ (pullback f g).Modules 0).app N) ≪≫
    (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
        (pullback f g).sheaf).comparisonLeft (pulledBackFlatRes (pullback.fst f g) F)
      ((CochainComplex.singleFunctor (TensorModules (pullback f g)) 0).obj N)
      (kFlat_pulledBackFlatRes (pullback.fst f g) F) ≪≫
    DerivedCategory.Q.mapIso (boxTotalSingleIso (pullback.fst f g) F N) ≪≫
    @asIso _ _ _ _ (DerivedCategory.Q.map
        (((boxTensorFunctor (pullback.fst f g) N).mapHomologicalComplex
          (ComplexShape.up ℤ)).map (TorFormula.flatResHom X F)))
      ((DerivedCategory.isIso_Q_map_iff_quasiIso
        (C := TensorModules (pullback f g)) _).2
        (quasiIso_map_boxTensorFunctor_flatResHom k f g F G)) ≪≫
    DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
      (boxTensorFunctor (pullback.fst f g) N) (ComplexShape.up ℤ) 0).app F) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ (pullback f g).Modules 0).app _).symm

end AlgebraicGeometry
