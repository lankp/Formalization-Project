/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/RecoveringMorphisms/Faithful.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import SchemeTheory.EtaleCohomology.SmallEtaleRingedSite
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange

/-!
# The map of étale structure sheaves of a morphism of schemes

## Main definitions

* `AlgebraicGeometry.structureSharp`: the homomorphism `𝒪_Y ⟶ a_* 𝒪_X` of étale sheaves of rings for
  a morphism `a : X ⟶ Y`.

## References

* [Stacks Project, Tag 04LW](https://stacks.math.columbia.edu/tag/04LW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable (B : BigEtaleSite.{u})

/-- The projection `X ×_Y V ⟶ V`, natural in the `Y`-scheme `V`. -/
def baseChangeProjection {X Y : B.Scheme} (a : X ⟶ Y) :
    Over.pullback a ⋙ Over.forget X ⟶ Over.forget Y :=
  Functor.whiskerRight (Over.mapPullbackAdj a).counit (Over.forget Y)

/-- The projection `X ×_Y V ⟶ V`, natural in the étale `Y`-scheme `V`. -/
def smallEtaleProjection {X Y : B.Scheme} (a : X ⟶ Y) :
    smallEtaleBaseChange B a ⋙ SmallEtale.toScheme B X.obj X.property ⟶
      SmallEtale.toScheme B Y.obj Y.property :=
  Functor.whiskerLeft (SmallEtale.inclusion B Y.obj Y.property)
    (Functor.whiskerRight (baseChangeProjection B a) B.inclusion)

/-- The homomorphism `𝒪_Y ⟶ a_* 𝒪_X` of étale sheaves of rings for a morphism `a : X ⟶ Y`: the
pullback of functions along `X ×_Y V ⟶ V`. -/
def structureSharp {X Y : B.Scheme} (a : X ⟶ Y) :
    SmallEtale.commRingStructureSheaf B Y.obj Y.property ⟶
      ((smallEtaleBaseChange B a).sheafPushforwardContinuous CommRingCat.{u}
          (SmallEtale.topology B Y.obj Y.property)
          (SmallEtale.topology B X.obj X.property)).obj
        (SmallEtale.commRingStructureSheaf B X.obj X.property) :=
  ⟨Functor.whiskerRight (NatTrans.op (smallEtaleProjection B a)) Scheme.Γ⟩

end AlgebraicGeometry
