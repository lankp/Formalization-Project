/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatOverTensorPullbackExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements and docstrings
revised.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import Preliminaries.CohomologyOnSites.TorAmplitude.Stalks
public import Preliminaries.MoreOnAlgebra.Tor.Independence
public import Preliminaries.ModulesOnSites.ExtendScalarsTensorFlat
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkTensorSheafifyLocallySmall
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkAcyclic
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkColimits
public import Preliminaries.MoreOnAlgebra.Homology.KFlat
public import Preliminaries.SitesAndSheaves.Point.ConservativeFamily
public import Preliminaries.CohomologyOfSheaves.KFlat.Defs
public import Preliminaries.MoreOnAlgebra.TotalComplexTransport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureModuleStalkFunctorAtPoint
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedTensorPullbackSingle
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelativeStalks

/-!
# Exactness of the tensor product with a module flat over the target

Let $f \colon X \to Y$ be a morphism of algebraic spaces and let `G` be an $\mathcal{O}_X$-module.

## Main definitions

* `AlgebraicGeometry.Space.tensorPullbackFunctor`: the functor from $\mathcal{O}_Y$-modules to
  $\mathcal{O}_X$-modules that sends `N` to $G \otimes f^*N$.

## Main results

* `AlgebraicGeometry.Space.preservesFiniteColimits_tensorPullbackFunctor`: the functor is right
  exact.
* `AlgebraicGeometry.Space.preservesFiniteLimits_tensorPullbackFunctor`: it is left exact if `G` is
  flat over `Y`.

## References

* [Stacks Project, Tag 05V5](https://stacks.math.columbia.edu/tag/05V5)
* [Stacks Project, Tag 05VU](https://stacks.math.columbia.edu/tag/05VU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
  (G : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))

/-- The functor from $\mathcal{O}_Y$-modules to $\mathcal{O}_X$-modules that sends `N` to $G \otimes
f^*N$. -/
def tensorPullbackFunctor :
    Modules.{u, u} B S hS Y.1 Y.2 ⥤ Modules.{u, u} B S hS X.1 X.2 :=
  DCAG.Cohomology.DerivedPullbackOfToposHom.tensorPullback (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f) G

/-- The stalk of $G \otimes f^*N$ at a geometric point $\bar x$ is $G_{\bar x} \otimes
(\mathcal{O}_{X, \bar x} \otimes N_{f(\bar x)})$, naturally in `N`. -/
def tensorPullbackStalkIso (x : GeometricPoint B S hS X.1) :
    tensorPullbackFunctor f G ⋙ structureModuleStalkFunctorAtPoint B S hS X x ≅
      structureModuleStalkFunctorAtPoint B S hS Y (geometricPointMap f.hom x) ⋙
        (ModuleCat.extendScalars.{u, u, u} (smallEtaleStalkPullbackRingMap B S hS f x) ⋙
          (curriedTensor _).obj ((structureModuleStalkFunctorAtPoint B S hS X x).obj G)) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules
      (DCAG.SheafOfModules.SitePointStalkSheafify.LocallySmall.stalkSheafTensorNatIso
        (etaleSitePoint B S hS X.1 x X.2) (smallEtaleRingedTopos B S hS X).O G) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (pullbackStalkFunctorIso f x) _ ≪≫
    Functor.associator _ _ _

/-- The two forms of the stalk of `G` at a geometric point, as an isomorphism of abelian groups. -/
private def structureModuleStalkAddEquiv (x : GeometricPoint B S hS X.1) :
    ((structureModuleStalkFunctorAtPoint B S hS X x).obj G : Type u) ≃+
      geometricModuleStalk B S hS X x G :=
  (DCAG.moduleStalkLargeLinearEquiv (etaleSitePoint B S hS X.1 x X.2)
    (smallEtaleRingedTopos B S hS X).O G).symm.toAddEquiv.trans
    (geometricModuleStalkAddEquiv B S hS X x G)

/-- The isomorphism of the two forms of the stalk of `G` is linear over the isomorphism of the two
forms of the stalk of the structure sheaf. -/
private theorem structureModuleStalkAddEquiv_smul (x : GeometricPoint B S hS X.1)
    (r : DCAG.ringFiber (etaleSitePoint B S hS X.1 x X.2) (smallEtaleRingedTopos B S hS X).O.obj)
    (m : ((structureModuleStalkFunctorAtPoint B S hS X x).obj G : Type u)) :
    structureModuleStalkAddEquiv G x (r • m) =
      pointStalkRingEquiv B S hS X x r • structureModuleStalkAddEquiv G x m :=
  (congrArg (geometricModuleStalkAddEquiv B S hS X x G)
    ((DCAG.moduleStalkLargeLinearEquiv (etaleSitePoint B S hS X.1 x X.2)
      (smallEtaleRingedTopos B S hS X).O G).symm.map_smul r m)).trans
    (geometricModuleStalkAddEquiv_smul B S hS X x G r _)

/-- If `G` is flat over `Y` at a geometric point of `X`, then its stalk is flat over the stalk of
the structure sheaf of `Y` at the image. -/
theorem flat_geometricStalk_of_isFlatOverAtGeometricPoint (x : GeometricPoint B S hS X.1)
    (hG : IsFlatOverAtGeometricPoint B S hS f G x) :
    letI : Module (DCAG.ringFiber (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2)
        (smallEtaleRingedTopos B S hS Y).O.obj)
        ((structureModuleStalkFunctorAtPoint B S hS X x).obj G) :=
      Module.compHom _ (smallEtaleStalkPullbackRingMap B S hS f x)
    Module.Flat (DCAG.ringFiber (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2)
        (smallEtaleRingedTopos B S hS Y).O.obj)
        ((structureModuleStalkFunctorAtPoint B S hS X x).obj G) := by
  let R₀ := DCAG.ringFiber (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2)
    (smallEtaleRingedTopos B S hS Y).O.obj
  let N := geometricModuleStalk B S hS X x G
  let Ret := etaleLocalRing B S hS Y.1 (geometricPointMap f.hom x)
  let eR := pointStalkRingEquiv B S hS Y (geometricPointMap f.hom x)
  let γ := etaleLocalRingMap X.2 f.hom x
  let : Module Ret N := Module.compHom N γ
  have : Module.Flat Ret N := hG
  let : Algebra R₀ Ret := eR.toRingHom.toAlgebra
  let : Module R₀ N := Module.compHom N (γ.comp eR.toRingHom)
  have : IsScalarTower R₀ Ret N :=
    ⟨fun r s n ↦ by
      change (γ (eR r * s)) • n = (γ (eR r)) • ((γ s) • n)
      rw [map_mul, mul_smul]⟩
  have : Module.Flat R₀ Ret := RingHom.Flat.of_bijective (f := eR.toRingHom) eR.bijective
  have : Module.Flat R₀ N := Module.Flat.trans _ Ret N
  let : Module R₀ ((structureModuleStalkFunctorAtPoint B S hS X x).obj G) :=
    Module.compHom _ (smallEtaleStalkPullbackRingMap B S hS f x)
  refine Module.Flat.of_linearEquiv
    (AddEquiv.toLinearEquiv (R := R₀) (M₂ := N) (structureModuleStalkAddEquiv G x) fun r m ↦ ?_)
  exact (structureModuleStalkAddEquiv_smul G x _ m).trans
    (congrArg (fun k : R₀ →+* _ ↦ k r • structureModuleStalkAddEquiv G x m)
      (pointStalkRingEquiv_comp_smallEtaleStalkPullbackRingMap B S hS f x))

/-- If `G` is flat over `Y` at a geometric point of `X`, then the stalk of $G \otimes f^*N$ at the
point is a left exact functor of `N`. -/
theorem preservesFiniteLimits_tensorPullbackFunctor_comp_stalk (x : GeometricPoint B S hS X.1)
    (hG : IsFlatOverAtGeometricPoint B S hS f G x) :
    PreservesFiniteLimits
      (tensorPullbackFunctor f G ⋙ structureModuleStalkFunctorAtPoint B S hS X x) := by
  have : PreservesFiniteLimits
      (structureModuleStalkFunctorAtPoint B S hS Y (geometricPointMap f.hom x)) :=
    DCAG.preservesFiniteLimits_sheafModuleFiberOfCommRing
      (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2)
      (smallEtaleRingedTopos B S hS Y).O
  have := ModuleCat.preservesFiniteLimits_extendScalars_comp_tensorLeft
    (smallEtaleStalkPullbackRingMap B S hS f x)
    ((structureModuleStalkFunctorAtPoint B S hS X x).obj G)
    (flat_geometricStalk_of_isFlatOverAtGeometricPoint f G x hG)
  exact preservesFiniteLimits_of_natIso (tensorPullbackStalkIso f G x).symm

/-- The stalk of $G \otimes f^*N$ at a geometric point of `X` is a right exact functor of `N`. -/
theorem preservesFiniteColimits_tensorPullbackFunctor_comp_stalk (x : GeometricPoint B S hS X.1) :
    PreservesFiniteColimits
      (tensorPullbackFunctor f G ⋙ structureModuleStalkFunctorAtPoint B S hS X x) := by
  have : PreservesFiniteColimits
      (structureModuleStalkFunctorAtPoint B S hS Y (geometricPointMap f.hom x)) :=
    ((exactFunctor_iff _).mp (DCAG.exactFunctor_sheafModuleFiberOfCommRing
      (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2)
      (smallEtaleRingedTopos B S hS Y).O)).2
  have := ModuleCat.preservesFiniteColimits_extendScalars_comp_tensorLeft
    (smallEtaleStalkPullbackRingMap B S hS f x)
    ((structureModuleStalkFunctorAtPoint B S hS X x).obj G)
  exact preservesFiniteColimits_of_natIso (tensorPullbackStalkIso f G x).symm

/-- The functor that sends `N` to $G \otimes f^*N$ is right exact. -/
theorem preservesFiniteColimits_tensorPullbackFunctor :
    PreservesFiniteColimits (tensorPullbackFunctor f G) :=
  DCAG.Cohomology.DerivedPullbackOfToposHom.preservesFiniteColimits_tensorPullback
    (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y) _ G

/-- The functor that sends `N` to $G \otimes f^*N$ is additive. -/
instance additive_tensorPullbackFunctor : (tensorPullbackFunctor f G).Additive := by
  have := preservesFiniteColimits_tensorPullbackFunctor f G
  have : PreservesBinaryBiproducts (tensorPullbackFunctor f G) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- If `G` is flat over `Y` at every geometric point of `X`, then the functor that sends `N` to $G
\otimes f^*N$ is left exact. -/
theorem preservesFiniteLimits_tensorPullbackFunctor
    (hG : ∀ x, IsFlatOverAtGeometricPoint B S hS f G x) :
    PreservesFiniteLimits (tensorPullbackFunctor f G) := by
  refine (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).2
    fun σ hσ ↦ ⟨?_, ?_⟩
  · refine (DCAG.exact_iff_forall_exact_map_sheafModuleFiberOfCommRing
      (smallEtaleRingedTopos B S hS X).O
      (isConservativeFamilyOfPoints_etaleSitePoint B S hS X.1 X.2) _).2 ?_
    rintro ⟨Φ, hΦ⟩
    obtain ⟨x, rfl⟩ := (ObjectProperty.ofObj_iff _ Φ).1 hΦ
    have h₁ := preservesFiniteLimits_tensorPullbackFunctor_comp_stalk f G x (hG x)
    have h₂ := preservesFiniteColimits_tensorPullbackFunctor_comp_stalk f G x
    exact hσ.exact.map (tensorPullbackFunctor f G ⋙ structureModuleStalkFunctorAtPoint B S hS X x)
  · have := hσ.mono_f
    let T : ShortComplex (Modules.{u, u} B S hS X.1 X.2) :=
      ShortComplex.mk (0 : (tensorPullbackFunctor f G).obj σ.X₁ ⟶
          (tensorPullbackFunctor f G).obj σ.X₁)
        ((tensorPullbackFunctor f G).map σ.f) zero_comp
    refine (T.exact_iff_mono rfl).1 ?_
    refine (DCAG.exact_iff_forall_exact_map_sheafModuleFiberOfCommRing
      (smallEtaleRingedTopos B S hS X).O
      (isConservativeFamilyOfPoints_etaleSitePoint B S hS X.1 X.2) _).2 ?_
    rintro ⟨Φ, hΦ⟩
    obtain ⟨x, rfl⟩ := (ObjectProperty.ofObj_iff _ Φ).1 hΦ
    have h₁ := preservesFiniteLimits_tensorPullbackFunctor_comp_stalk f G x (hG x)
    have hz : (structureModuleStalkFunctorAtPoint B S hS X x).PreservesZeroMorphisms :=
      inferInstanceAs (DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS X.1 x X.2)
        (smallEtaleRingedTopos B S hS X).O).PreservesZeroMorphisms
    refine ((T.map (structureModuleStalkFunctorAtPoint B S hS X x)).exact_iff_mono
      ((structureModuleStalkFunctorAtPoint B S hS X x).map_zero _ _)).2 ?_
    have := h₁.preservesFiniteLimits WalkingCospan
    have : (tensorPullbackFunctor f G ⋙
        structureModuleStalkFunctorAtPoint B S hS X x).PreservesMonomorphisms :=
      preservesMonomorphisms_of_preservesLimitsOfShape _
    exact (tensorPullbackFunctor f G ⋙ structureModuleStalkFunctorAtPoint B S hS X x).map_mono σ.f

end AlgebraicGeometry.Space

end
