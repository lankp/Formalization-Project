/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleAbelianExtensionByZeroExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAbelianExtensionByZeroStalkMap
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAbelianExtensionByZeroCounit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAbelianExtensionByZeroStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkExactness
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardRightExact

/-!
# Extension by zero of abelian sheaves along an étale morphism is exact

Let `f : X ⟶ Y` be an étale morphism of algebraic spaces over `S`. Extension by zero of abelian
sheaves along `f` is a left adjoint, and it preserves monomorphisms, because its stalk at a
geometric point `x̄` of `Y` is the direct sum of the stalks at the lifts of `x̄` to `X`. So it is
exact ([Stacks, Tag 03DJ]).

## Main results

* `AlgebraicGeometry.Space.preservesMonomorphisms_abelianEtaleExtensionByZero`: extension by zero
  preserves monomorphisms.
* `AlgebraicGeometry.Space.preservesFiniteLimits_abelianEtaleExtensionByZero`: it is left exact.

## References

* [Stacks Project, Tag 03DJ](https://stacks.math.columbia.edu/tag/03DJ)
* [Stacks Project, Tag 03S3](https://stacks.math.columbia.edu/tag/03S3)
* [Stacks Project, Tag 08GU](https://stacks.math.columbia.edu/tag/08GU)
* [Stacks Project, Tag 04K5](https://stacks.math.columbia.edu/tag/04K5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

namespace EtaleShriekStalk

/-- A coproduct of monomorphisms of abelian groups is a monomorphism. -/
theorem mono_sigmaFunctor_map {α : Type u} {K K' : α → AddCommGrpCat.{u}}
    [HasCoproductsOfShape α AddCommGrpCat.{u}] (p : K ⟶ K')
    (hp : ∀ a, Mono (p a)) : Mono ((Sigma.functor α).map p) :=
  inferInstanceAs (Mono (CategoryTheory.Limits.Sigma.map p))

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
  (x : GeometricPoint B S hS Y.1)

/-- If the stalks of `ψ` at all lifts of `x` are monomorphisms, then so is the stalk of `f_! ψ` at
`x`. -/
@[stacks 08GU "the stalk of an extension by zero of a monomorphism"]
theorem mono_sheafFiber_extensionByZero_map
    {G H : Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u}} (ψ : G ⟶ H)
    (hψ : ∀ t : GeometricPointLift B S hS f.hom x,
      Mono ((liftSitePoint B S hS f t).sheafFiber.map ψ)) :
    Mono ((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.map
      ((abelianEtaleExtensionByZero B S hS f hf).map ψ)) :=
  @mono_of_mono_fac _ _ _ _ _ _ _ _
    (mono_comp' (inferInstance : Mono (stalkExtensionByZeroIso B S hS f hf x G).hom)
      (mono_sigmaFunctor_map ((stalkFamily B S hS f x).map ψ) hψ))
    (stalkExtensionByZeroIso_naturality B S hS f hf x ψ)

end EtaleShriekStalk

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)

/-- Extension by zero of abelian sheaves along an étale morphism is additive. -/
instance abelianEtaleExtensionByZero_additive :
    (abelianEtaleExtensionByZero B S hS f hf).Additive :=
  (abelianEtaleExtensionByZeroAdjunction B S hS f hf).left_adjoint_additive

/-- Extension by zero of abelian sheaves along an étale morphism preserves monomorphisms. -/
instance preservesMonomorphisms_abelianEtaleExtensionByZero :
    (abelianEtaleExtensionByZero B S hS f hf).PreservesMonomorphisms where
  preserves {G H} ψ hψ := by
    refine (((isConservativeFamilyOfPoints_etaleSitePoint B S hS Y.1
      Y.2).jointlyReflectMonomorphisms AddCommGrpCat.{u}).mono_iff _).2 fun Φ ↦ ?_
    obtain ⟨Φ, hΦ⟩ := Φ
    obtain ⟨x, rfl⟩ := (ObjectProperty.ofObj_iff _ Φ).1 hΦ
    exact EtaleShriekStalk.mono_sheafFiber_extensionByZero_map B S hS f hf x ψ fun _ ↦
      inferInstance

/-- Extension by zero of abelian sheaves along an étale morphism is left exact. -/
@[stacks 03DJ "left exactness for abelian sheaves along an étale morphism of algebraic spaces"]
instance preservesFiniteLimits_abelianEtaleExtensionByZero :
    PreservesFiniteLimits (abelianEtaleExtensionByZero B S hS f hf) := by
  have : PreservesColimitsOfSize.{0, 0} (abelianEtaleExtensionByZero B S hS f hf) :=
    (abelianEtaleExtensionByZeroAdjunction B S hS f hf).leftAdjoint_preservesColimits
  have : (abelianEtaleExtensionByZero B S hS f hf).PreservesHomology :=
    Functor.preservesHomology_of_preservesMonos_and_cokernels _
  exact Functor.preservesFiniteLimits_of_preservesHomology _

end AlgebraicGeometry.Space

end
