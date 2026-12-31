/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/Morphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Preliminaries.MoreOnAlgebra.RingTheory.PseudoCoherentMap.Defs

/-!
# Perfect morphisms of schemes

A morphism of schemes is perfect if it is locally of finite type and the map on sections over all
compatible pairs of affine opens is a perfect ring map.

## Main definitions

* `AlgebraicGeometry.Perfect`

## References

* [Stacks Project, Lemma 37.61.1 (Tag 0686)](https://stacks.math.columbia.edu/tag/0686)
* [Stacks Project, Definition 37.61.2 (Tag 0687)](https://stacks.math.columbia.edu/tag/0687)
* [Stacks Project, Definition 15.84.1 (Tag 067H)](https://stacks.math.columbia.edu/tag/067H)
-/

@[expose] public noncomputable section

open CategoryTheory DCAG.TorAmplitude

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry

universe u

/-- A morphism of schemes `f : X ⟶ S` is perfect if it is locally of finite type and, for every
affine open `U ⊆ X` and every affine open `V ⊆ S` with `U ⊆ f ⁻¹ᵁ V`, the induced map on sections
`Γ(S, V) ⟶ Γ(X, U)` is a perfect ring map. -/
@[mk_iff, stacks 0687]
public class Perfect {X S : Scheme.{u}} (f : X ⟶ S) : Prop extends LocallyOfFiniteType f where
  /-- The map on sections induced by any compatible pair of affine opens is a perfect ring
  map. -/
  perfect_appLE (f) :
    ∀ (U : X.Opens) (_ : IsAffineOpen U) (V : S.Opens) (_ : IsAffineOpen V)
      (hUV : U ≤ f ⁻¹ᵁ V),
        letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
        ∀ D : CertifiedDerivedTensoring.{u, u} Γ(S, V),
          RingHom.IsPerfectRingMap Γ(S, V) Γ(X, U) D.tensor D.comparison D.isLeftDerived

end AlgebraicGeometry
