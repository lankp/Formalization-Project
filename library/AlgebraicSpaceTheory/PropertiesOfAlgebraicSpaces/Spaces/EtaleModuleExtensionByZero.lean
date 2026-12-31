/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleModuleExtensionByZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.CategoryTheory.Sites.Abelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullback
public import Preliminaries.ModulesOnSites.Sheaf.PullbackEssentiallySmall

/-!
# Extension by zero of modules along an étale morphism of algebraic spaces

Let `f : X ⟶ Y` be an étale morphism of algebraic spaces over `S`.  The restriction of modules along
`f` has a left adjoint `f_!`, the extension by zero.  This is Stacks 03DI for the small étale sites.

## Main definitions

* `AlgebraicGeometry.Space.etaleModuleLowerShriek`: the functor `f_! : Mod(𝒪_X) ⥤ Mod(𝒪_Y)`.
* `AlgebraicGeometry.Space.etaleModuleLowerShriekAdjunction`: the adjunction `f_! ⊣ f^*`.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 0797](https://stacks.math.columbia.edu/tag/0797)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The restriction of modules along an étale morphism of algebraic spaces has a left adjoint. -/
instance isRightAdjoint_etaleModulePullback (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    (etaleModulePullback.{u, u} B S hS f hf).IsRightAdjoint := by
  have h₁ : EssentiallySmall.{u} (smallEtaleRingedSite B S hS X.1 X.2).C :=
    inferInstanceAs (EssentiallySmall.{u} (SmallEtale B S hS X.1))
  have h₂ : LocallySmall.{u} (smallEtaleRingedSite B S hS Y.1 Y.2).C :=
    inferInstanceAs (LocallySmall.{u} (SmallEtale B S hS Y.1))
  have h₃ : HasWeakSheafify (smallEtaleRingedSite B S hS Y.1 Y.2).J AddCommGrpCat.{u} :=
    inferInstanceAs (HasWeakSheafify (SmallEtale.topology B S hS Y.1) AddCommGrpCat.{u})
  have h₄ : (smallEtaleRingedSite B S hS Y.1 Y.2).J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
    inferInstanceAs ((SmallEtale.topology B S hS Y.1).WEqualsLocallyBijective AddCommGrpCat.{u})
  unfold etaleModulePullback
  exact @SheafOfModules.pushforward_isRightAdjoint_of_essentiallySmall.{u, u, u, u + 1, u + 1}
    _ _ _ _ h₁ h₂ (smallEtaleRingedSite B S hS X.1 X.2).J
    (smallEtaleRingedSite B S hS Y.1 Y.2).J (smallEtalePostcomp B S hS f hf)
    (smallEtaleRingedSite_isContinuous_smallEtalePostcomp B S hS f hf) _ _ _ h₃ h₄

/-- The extension by zero `f_! : Mod(𝒪_X) ⥤ Mod(𝒪_Y)` along an étale morphism `f : X ⟶ Y`: the left
adjoint of the restriction of modules. -/
def etaleModuleLowerShriek (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    Modules.{u, u} B S hS X.1 X.2 ⥤ Modules.{u, u} B S hS Y.1 Y.2 :=
  (etaleModulePullback.{u, u} B S hS f hf).leftAdjoint

/-- Extension by zero along an étale morphism is left adjoint to the restriction of modules. -/
def etaleModuleLowerShriekAdjunction (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    etaleModuleLowerShriek B S hS f hf ⊣ etaleModulePullback.{u, u} B S hS f hf :=
  Adjunction.ofIsRightAdjoint (etaleModulePullback.{u, u} B S hS f hf)

/-- Extension by zero of modules along an étale morphism is a left adjoint. -/
instance isLeftAdjoint_etaleModuleLowerShriek (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    (etaleModuleLowerShriek B S hS f hf).IsLeftAdjoint :=
  (etaleModuleLowerShriekAdjunction B S hS f hf).isLeftAdjoint

/-- Extension by zero of modules along an étale morphism is additive. -/
instance etaleModuleLowerShriek_additive (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    (etaleModuleLowerShriek B S hS f hf).Additive :=
  letI : (etaleModulePullback.{u, u} B S hS f hf).Additive := { map_add := rfl }
  (etaleModuleLowerShriekAdjunction B S hS f hf).left_adjoint_additive

/-- Extension by zero of modules along an étale morphism is right exact. -/
instance preservesFiniteColimits_etaleModuleLowerShriek (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) :
    PreservesFiniteColimits (etaleModuleLowerShriek B S hS f hf) :=
  letI : PreservesColimitsOfSize.{0, 0} (etaleModuleLowerShriek B S hS f hf) :=
    (etaleModuleLowerShriekAdjunction B S hS f hf).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits _

end AlgebraicGeometry.Space

end
