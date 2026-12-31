/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleAbelianExtensionByZeroStalkMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAbelianExtensionByZeroStalk

/-!
# The stalks of an extension by zero of a morphism of abelian sheaves

Let `f : X ⟶ Y` be an étale morphism of algebraic spaces over `S`, let `ψ` be a morphism of abelian
sheaves on the small étale site of `X` and let `x̄` be a geometric point of `Y`. The stalk of
`f_! ψ` at `x̄` is the direct sum of the stalks of `ψ` at the lifts of `x̄` ([Stacks, Tag 08GU]).

## Main results

* `AlgebraicGeometry.Space.EtaleShriekStalk.isIso_sheafFiber_extensionByZero_map`: the stalk of
  `f_! ψ` is an isomorphism if the stalks of `ψ` at the lifts are.

## References

* [Stacks Project, Tag 08GU](https://stacks.math.columbia.edu/tag/08GU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

namespace EtaleShriekStalk

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
  (x : GeometricPoint B S hS Y.1)

/-- If the stalks of `ψ` at all lifts of `x̄` are isomorphisms, then so is the stalk of `f_! ψ` at
`x̄`. -/
@[stacks 08GU "the stalk of an extension by zero of a map"]
theorem isIso_sheafFiber_extensionByZero_map
    {G H : Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u}} (ψ : G ⟶ H)
    (hψ : ∀ t : GeometricPointLift B S hS f.hom x,
      IsIso ((liftSitePoint B S hS f t).sheafFiber.map ψ)) :
    IsIso ((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.map
      ((abelianEtaleExtensionByZero B S hS f hf).map ψ)) := by
  have : IsIso ((stalkFamily B S hS f x).map ψ) := (isIso_pi_iff _).2 hψ
  have : IsIso ((stalkFamily B S hS f x ⋙
      Sigma.functor (GeometricPointLift B S hS f.hom x)).map ψ) :=
    inferInstanceAs (IsIso ((Sigma.functor (GeometricPointLift B S hS f.hom x)).map
      ((stalkFamily B S hS f x).map ψ)))
  rw [(Iso.eq_comp_inv _).2 (stalkExtensionByZeroIso_naturality B S hS f hf x ψ)]
  exact IsIso.comp_isIso' (IsIso.comp_isIso' inferInstance this) inferInstance

end EtaleShriekStalk

end AlgebraicGeometry.Space

end
