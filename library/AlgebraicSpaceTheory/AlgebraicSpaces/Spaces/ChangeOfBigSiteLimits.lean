/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChangeOfBigSiteLimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.ChangeBigSiteSections

/-!
# The inverse image on a larger big fppf site reflects limits of algebraic spaces

## Main definitions

* `AlgebraicGeometry.isLimitOfIsLimitChangeBigSite`

## References

* [Stacks Project, Tag 03FP](https://stacks.math.columbia.edu/tag/03FP)
* [Stacks Project, Tag 04W1](https://stacks.math.columbia.edu/tag/04W1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w w' u

namespace AlgebraicGeometry

variable (B B' : BigFppfSite.{u}) (h : IsContained (τ := .fppf) B B') (S : Scheme.{u})
  (hS : B.Contains S)

/-- A cone of algebraic spaces over `S` is a limit cone of presheaves if its inverse image on a
larger big fppf site is. -/
def isLimitOfIsLimitChangeBigSite {J : Type w} [Category.{w'} J]
    {D : J ⥤ AlgebraicSpaces B S hS} (c : Cone D)
    (hc : IsLimit ((ObjectProperty.ι _).mapCone ((changeBigSite B B' h S hS).mapCone c))) :
    IsLimit ((ObjectProperty.ι _).mapCone c) := by
  let J₀ := overTopology .fppf B S hS
  let K := overTopology .fppf B' S (largerContains h hS)
  let i := inclusionOver h S hS
  let toSheaf : AlgebraicSpaces B S hS ⥤ Sheaf J₀ (Type u) :=
    ObjectProperty.lift _ (ObjectProperty.ι _) fun X ↦ X.property.isSheaf
  have h1 : IsLimit ((toSheaf ⋙ i.sheafPullback (Type u) J₀ K).mapCone c) :=
    isLimitOfReflects (sheafToPresheaf K (Type u)) hc
  have h2 : IsLimit (toSheaf.mapCone c) :=
    IsLimit.mapConeEquiv
      (Functor.isoWhiskerLeft toSheaf (changeBigSiteSheafUnitIso B B' h S hS).symm ≪≫
        toSheaf.rightUnitor)
      (isLimitOfPreserves (i.sheafPushforwardContinuous (Type u) J₀ K) h1)
  exact isLimitOfPreserves (sheafToPresheaf J₀ (Type u)) h2

end AlgebraicGeometry
