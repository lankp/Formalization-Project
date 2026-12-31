/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedModulePullbackKFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DerivedPullbackComposition
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DerivedPullbackTriangulated
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelativelyPerfect
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationComposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.DerivedModulePullbacksExistence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackExists
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Preliminaries.ModulesOnSites.FiniteLocallyFreeOfRank

/-!
# The derived pullback is computed by K-flat complexes

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleModuleKFlat`: the K-flat complexes of flat modules on an
  algebraic space.

## Main results

* `AlgebraicGeometry.Space.isIso_smallEtaleDerivedModulePullbackComparison_app`: the map
  `Lf^* K ⟶ f^* K` is an isomorphism for a K-flat complex `K` of flat modules.
* `AlgebraicGeometry.Space.smallEtaleModuleKFlat_of_isStrictlyLE`: a bounded above complex of flat
  modules is K-flat.

## References

* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackOfToposHom
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction (IsKFlat hasResolutions_isKFlat)

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

/-- The left derived functor of the pullback exists for spaces given as pairs `⟨F, hF⟩`, for which
instance search does not find the general instance. -/
instance hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy_mk
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}
    {hG : IsAlgebraicSpace B S hS G} (f : (⟨F, hF⟩ : AlgebraicSpaces B S hS) ⟶ ⟨G, hG⟩) :
    (smallEtaleModulePullbackOnHomotopy B S hS f).HasLeftDerivedFunctor
      (smallEtaleModuleQuasiIso B S hS ⟨G, hG⟩) :=
  hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy B S hS f

variable (Y) in
/-- The K-flat complexes of flat `𝒪_Y`-modules. -/
abbrev smallEtaleModuleKFlat :
    ObjectProperty (HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))
      (ComplexShape.up ℤ)) :=
  IsKFlat (Y := smallEtaleRingedTopos B S hS Y)

/-- For a K-flat complex `K` of flat `𝒪_Y`-modules the map `Lf^* K ⟶ f^* K` is an isomorphism. -/
theorem isIso_smallEtaleDerivedModulePullbackComparison_app (f : X ⟶ Y)
    (K : HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))
      (ComplexShape.up ℤ))
    (hK : smallEtaleModuleKFlat B S hS Y K) :
    IsIso ((smallEtaleDerivedModulePullbackComparison B S hS f).app K) :=
  isIso_derivedPullbackComparison_app (smallEtaleRingedToposHom B S hS f)
    (IsKFlat (Y := smallEtaleRingedTopos B S hS Y))
    (hasResolutions_isKFlat (Y := smallEtaleRingedTopos B S hS Y))
    (pullbackInvertsQuasiIso_isKFlat (smallEtaleRingedToposHom B S hS f)) K hK

attribute [local instance] DCAG.SheafOfModules.KFlatResolution.hasTotal in
variable (Y) in
/-- A bounded above complex of flat `𝒪_Y`-modules is K-flat. -/
theorem smallEtaleModuleKFlat_of_isStrictlyLE
    (K : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) ℤ) (n : ℤ)
    [K.IsStrictlyLE n]
    (hflat : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS Y).O) (K.X i)) :
    smallEtaleModuleKFlat B S hS Y ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K) :=
  ⟨CochainComplex.KFlatBifunctor.kFlat_of_isStrictlyLE _ K n
    (DCAG.SheafOfModules.KFlatResolution.preservesColimitsOfShape_nat_sheafTensor_obj _)
    (DCAG.SheafOfModules.KFlatResolution.acyclic_of_isColimit_nat _) fun q ↦
      DCAG.SheafOfModules.KFlatResolution.kFlat_single_of_isFlat _ _ (hflat q) q,
    hflat⟩

end AlgebraicGeometry.Space
