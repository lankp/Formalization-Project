/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeSpecFinish/AlgebraStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.Skyscraper
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic

/-!
# Stalks of the pullback of an algebra sheaf

Let `g : T ⟶ S` be a morphism of schemes and `A` a sheaf of commutative `𝒪_S`-algebras. The stalk at
`t` of the pullback `g⁻¹A ⊗_{g⁻¹𝒪_S} 𝒪_T` is the tensor product of the stalks.

## Main results

* `DCAG.AffineAlgebraEquivalence.preservesColimitsOfShape_stalkOnSheaf`: the stalk functor on
  sheaves of commutative rings preserves pushouts.
* `DCAG.AffineAlgebraEquivalence.isPushout_stalk_algebraPullback`: the stalk of the pullback of an
  algebra sheaf is a pushout of the stalks.

## References

* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry
open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.AffineAlgebraEquivalence

variable {T S : Scheme.{u}} (g : T ⟶ S)

/-- The stalk at a point, as a functor on sheaves of commutative rings. -/
public abbrev stalkOnSheaf (t : T) :
    TopCat.Sheaf CommRingCat.{u} T.toTopCat ⥤ CommRingCat.{u} :=
  TopCat.Sheaf.forget CommRingCat.{u} T.toTopCat ⋙
    TopCat.Presheaf.stalkFunctor CommRingCat.{u} t

/-- The stalk functor on sheaves of commutative rings preserves pushouts. -/
public theorem preservesColimitsOfShape_stalkOnSheaf (t : T) :
    PreservesColimitsOfShape WalkingSpan (stalkOnSheaf (T := T) t) := by
  classical
  exact (show PreservesColimitsOfSize.{0, 0} (stalkOnSheaf (T := T) t) from
    (stalkSkyscraperSheafAdjunction t).leftAdjoint_preservesColimits).preservesColimitsOfShape

/-- The stalk at `t` of the pullback of a sheaf of `𝒪_S`-algebras `A` along `g : T ⟶ S` is the
pushout of the stalks of `g⁻¹A` and `𝒪_T` over that of `g⁻¹𝒪_S`. -/
public theorem isPushout_stalk_algebraPullback (A : DCAG.RelativeSpec.AlgebraSheaf S) (t : T) :
    IsPushout
      ((stalkOnSheaf t).map ((TopCat.Sheaf.pullback CommRingCat g.base).map A.hom))
      ((stalkOnSheaf t).map (inverseImageStructureMap g))
      ((stalkOnSheaf t).map ((algebraPullbackMap g).app A))
      ((stalkOnSheaf t).map ((algebraPullback g).obj A).hom) :=
  @IsPushout.map _ _ _ _ (stalkOnSheaf t) _ _ _ _ _ _ _ _
    (preservesColimitsOfShape_stalkOnSheaf t).preservesColimit
    (algebraPullback_isPushout g A)

end DCAG.AffineAlgebraEquivalence

end

end
