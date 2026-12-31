/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulePullbackFlatExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ElementaryEtaleNeighborhood
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleLocalRingMap
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.LocalProperties.EtaleLocalList
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleStalkConservative
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkAcyclic
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import SchemeTheory.Descent.LocalProperties.CohenMacaulay
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.MoreOnMorphisms.Fibres

/-!
# Exactness of the inverse image of modules along a flat morphism

Let `g : X' ⟶ X` be a flat morphism of algebraic spaces. Then `g^*` on `𝒪_X`-modules preserves
finite limits. At a geometric point `x` of `X'` the stalk of `g^*F` is the base change of the stalk
of `F` at `g(x)` along a flat ring map (Stacks 05VQ), and exactness can be checked on stalks.

## Main results

* `AlgebraicGeometry.Space.flat_smallEtaleStalkPullbackRingMap`: the map of stalks of the structure
  sheaves is flat.
* `AlgebraicGeometry.Space.preservesFiniteLimits_modulePullback_of_isFlat_hom`: `g^*` is left exact.

## References

* [Stacks Project, Tag 05VQ](https://stacks.math.columbia.edu/tag/05VQ)
* [Stacks Project, Tag 05V5](https://stacks.math.columbia.edu/tag/05V5)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X' X : AlgebraicSpaces B S hS}

/-- Let `g : X' ⟶ X` be a flat morphism of algebraic spaces and `x` a geometric point of `X'`. The
map `𝒪_{X, g(x)} ⟶ 𝒪_{X', x}` of stalks is flat. -/
theorem flat_smallEtaleStalkPullbackRingMap (g : X' ⟶ X) (hg : IsFlat B S hS g.hom)
    (x : GeometricPoint B S hS X'.1) :
    (smallEtaleStalkPullbackRingMap B S hS g x).Flat := by
  have hcomp : ((pointStalkRingEquiv B S hS X' x).toRingHom.comp
      (smallEtaleStalkPullbackRingMap B S hS g x)).Flat := by
    rw [pointStalkRingEquiv_comp_smallEtaleStalkPullbackRingMap B S hS g x]
    exact RingHom.Flat.comp
      (RingHom.Flat.of_bijective
        (pointStalkRingEquiv B S hS X (geometricPointMap g.hom x)).bijective)
      (flat_etaleLocalRingMap B S hS X'.2 X.2 g.hom hg x)
  have heq : (pointStalkRingEquiv B S hS X' x).symm.toRingHom.comp
        ((pointStalkRingEquiv B S hS X' x).toRingHom.comp
          (smallEtaleStalkPullbackRingMap B S hS g x)) =
      smallEtaleStalkPullbackRingMap B S hS g x :=
    RingHom.ext fun z ↦ (pointStalkRingEquiv B S hS X' x).symm_apply_apply _
  rw [← heq]
  exact RingHom.Flat.comp hcomp
    (RingHom.Flat.of_bijective (pointStalkRingEquiv B S hS X' x).symm.bijective)

/-- The stalk of `𝒪`-modules at a geometric point, as a module over the stalk of the structure
sheaf. -/
private def structureModuleStalkFunctor (Z : AlgebraicSpaces B S hS)
    (z : GeometricPoint B S hS Z.1) :
    Modules.{u, u} B S hS Z.1 Z.2 ⥤
      ModuleCat.{u} (DCAG.ringFiber (etaleSitePoint B S hS Z.1 z Z.2)
        (smallEtaleRingedTopos B S hS Z).O.obj) :=
  DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS Z.1 z Z.2)
    (smallEtaleRingedTopos B S hS Z).O

/-- The stalk functor at a geometric point preserves zero morphisms. -/
private instance preservesZeroMorphisms_structureModuleStalkFunctor (Z : AlgebraicSpaces B S hS)
    (z : GeometricPoint B S hS Z.1) :
    (structureModuleStalkFunctor B S hS Z z).PreservesZeroMorphisms :=
  inferInstanceAs (DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS Z.1 z Z.2)
    (smallEtaleRingedTopos B S hS Z).O).PreservesZeroMorphisms

/-- The stalk of `g^*F` at `x` is the base change of the stalk of `F` at `g(x)`, naturally in `F`
(Stacks 05VQ). -/
private def modulePullbackStalkFiberIso (g : X' ⟶ X) (x : GeometricPoint B S hS X'.1) :
    modulePullback B S hS g ⋙ structureModuleStalkFunctor B S hS X' x ≅
      structureModuleStalkFunctor B S hS X (geometricPointMap g.hom x) ⋙
        ModuleCat.extendScalars (smallEtaleStalkPullbackRingMap B S hS g x) :=
  DCAG.Sheaves.StalkPullback.stalkFunctorIso (smallEtaleRingedToposModulesHom B S hS g)
    (etaleSitePoint B S hS X'.1 x X'.2)
    (etaleSitePoint B S hS X.1 (geometricPointMap g.hom x) X.2)
    (smallEtaleInverseImageFiberIso B S hS g x)

/-- For `g` flat, `g^*` followed by the stalk functor at a geometric point preserves finite
limits. -/
private theorem preservesFiniteLimits_modulePullback_comp_stalk (g : X' ⟶ X)
    (hg : IsFlat B S hS g.hom) (x : GeometricPoint B S hS X'.1) :
    PreservesFiniteLimits
      (modulePullback B S hS g ⋙ structureModuleStalkFunctor B S hS X' x) := by
  have hstalk : PreservesFiniteLimits
      (structureModuleStalkFunctor B S hS X (geometricPointMap g.hom x)) :=
    DCAG.preservesFiniteLimits_sheafModuleFiberOfCommRing
      (etaleSitePoint B S hS X.1 (geometricPointMap g.hom x) X.2)
      (smallEtaleRingedTopos B S hS X).O
  have hext : PreservesFiniteLimits
      (ModuleCat.extendScalars.{u, u, u} (smallEtaleStalkPullbackRingMap B S hS g x)) :=
    ModuleCat.extendScalars_preservesFiniteLimits_of_flat _
      (flat_smallEtaleStalkPullbackRingMap B S hS g hg x)
  have hcomp : PreservesFiniteLimits
      (structureModuleStalkFunctor B S hS X (geometricPointMap g.hom x) ⋙
        ModuleCat.extendScalars (smallEtaleStalkPullbackRingMap B S hS g x)) :=
    comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_natIso (modulePullbackStalkFiberIso B S hS g x).symm

/-- The functor `g^*` followed by the stalk functor at a geometric point preserves finite
colimits. -/
private theorem preservesFiniteColimits_modulePullback_comp_stalk (g : X' ⟶ X)
    (x : GeometricPoint B S hS X'.1) :
    PreservesFiniteColimits
      (modulePullback B S hS g ⋙ structureModuleStalkFunctor B S hS X' x) := by
  obtain ⟨-, hstalk⟩ := (exactFunctor_iff _).mp
    (DCAG.exactFunctor_sheafModuleFiberOfCommRing
      (etaleSitePoint B S hS X.1 (geometricPointMap g.hom x) X.2)
      (smallEtaleRingedTopos B S hS X).O)
  have hstalk' : PreservesFiniteColimits
      (structureModuleStalkFunctor B S hS X (geometricPointMap g.hom x)) := hstalk
  have hext : PreservesFiniteColimits
      (ModuleCat.extendScalars.{u, u, u} (smallEtaleStalkPullbackRingMap B S hS g x)) :=
    ModuleCat.extendScalars_preservesFiniteColimits _
  have hcomp : PreservesFiniteColimits
      (structureModuleStalkFunctor B S hS X (geometricPointMap g.hom x) ⋙
        ModuleCat.extendScalars (smallEtaleStalkPullbackRingMap B S hS g x)) :=
    comp_preservesFiniteColimits _ _
  exact preservesFiniteColimits_of_natIso (modulePullbackStalkFiberIso B S hS g x).symm

/-- A short complex of modules is exact if its stalks at all geometric points are exact. -/
private theorem shortComplex_exact_of_forall_exact_map_stalk
    (T : ShortComplex (Modules.{u, u} B S hS X'.1 X'.2))
    (h : ∀ x : GeometricPoint B S hS X'.1,
      (T.map (structureModuleStalkFunctor B S hS X' x)).Exact) : T.Exact := by
  refine (DCAG.exact_iff_forall_exact_map_sheafModuleFiberOfCommRing
    (smallEtaleRingedTopos B S hS X').O
    (isConservativeFamilyOfPoints_etaleSitePoint B S hS X'.1 X'.2) _).2 ?_
  rintro ⟨Φ, hΦ⟩
  obtain ⟨x, rfl⟩ := (ObjectProperty.ofObj_iff _ Φ).1 hΦ
  exact h x

/-- The inverse image of modules along a flat morphism of algebraic spaces preserves finite
limits. -/
theorem preservesFiniteLimits_modulePullback_of_isFlat_hom (g : X' ⟶ X)
    (hg : IsFlat B S hS g.hom) :
    PreservesFiniteLimits (modulePullback B S hS g) := by
  have hleft := (modulePullbackAdjunction B S hS g).isLeftAdjoint
  have hbiprod : PreservesBinaryBiproducts (modulePullback B S hS g) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have hadd : (modulePullback B S hS g).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  refine (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).2 fun σ hσ ↦ ?_
  have hmono := hσ.mono_f
  refine ⟨?_, ?_⟩
  · refine shortComplex_exact_of_forall_exact_map_stalk B S hS _ fun x ↦ ?_
    have h₁ := preservesFiniteLimits_modulePullback_comp_stalk B S hS g hg x
    have h₂ := preservesFiniteColimits_modulePullback_comp_stalk B S hS g x
    exact hσ.exact.map (modulePullback B S hS g ⋙ structureModuleStalkFunctor B S hS X' x)
  · let T : ShortComplex (Modules.{u, u} B S hS X'.1 X'.2) :=
      ShortComplex.mk (0 : (modulePullback B S hS g).obj σ.X₁ ⟶
          (modulePullback B S hS g).obj σ.X₁)
        ((modulePullback B S hS g).map σ.f) zero_comp
    refine (T.exact_iff_mono rfl).1 ?_
    refine shortComplex_exact_of_forall_exact_map_stalk B S hS _ fun x ↦ ?_
    have h₁ := preservesFiniteLimits_modulePullback_comp_stalk B S hS g hg x
    have h₂ := preservesFiniteColimits_modulePullback_comp_stalk B S hS g x
    refine ((T.map (structureModuleStalkFunctor B S hS X' x)).exact_iff_mono
      ((structureModuleStalkFunctor B S hS X' x).map_zero _ _)).2 ?_
    exact preserves_mono_of_preservesLimit
      (modulePullback B S hS g ⋙ structureModuleStalkFunctor B S hS X' x) σ.f

end AlgebraicGeometry.Space

end
