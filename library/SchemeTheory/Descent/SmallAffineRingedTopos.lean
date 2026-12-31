/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/SmallAffineRingedTopos.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.ModulesOnSites.RingedTopos
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallAffineSite
public import SchemeTheory.TopologiesOnSchemes.SmallEtaleEssentiallySmall

/-!
# The small affine étale site and the ringed topos of the small étale site

The small affine étale site of a scheme `S` is a dense subsite of the small étale site. The small
étale site with the sheaf of rings `T ↦ Γ(T, 𝒪_T)` is a ringed topos.

## Main definitions

* `AlgebraicGeometry.SmallEtale.ringedTopos`: the ringed topos of the small étale site.

## Main results

* `AlgebraicGeometry.SmallAffineEtale.inclusion_isDenseSubsite`: the small affine étale site is a
  dense subsite of the small étale site.

## References

* [Stacks Project, Tag 0GZW](https://stacks.math.columbia.edu/tag/0GZW)
* [Stacks Project, Tag 04HR](https://stacks.math.columbia.edu/tag/04HR)
* [Stacks Project, Tag 0F1B](https://stacks.math.columbia.edu/tag/0F1B)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry

namespace SmallAffineEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The small affine étale site is a dense subsite of the small étale site. -/
instance inclusion_isDenseSubsite :
    (inclusion B S hS).IsDenseSubsite (topology B S hS) (SmallEtale.topology B S hS) :=
  (inclusion_isSpecialCocontinuous B S hS).2

/-- The inclusion of the small affine étale site into the small étale site is cocontinuous. -/
instance inclusion_isCocontinuous :
    (inclusion B S hS).IsCocontinuous (topology B S hS) (SmallEtale.topology B S hS) :=
  (inclusion_isSpecialCocontinuous B S hS).1

/-- Limits of sets indexed by the affine objects over an object of the small étale site exist. -/
instance hasLimitsOfShape_structuredArrow (X : (SmallEtale B S hS)ᵒᵖ) :
    HasLimitsOfShape (StructuredArrow X (inclusion B S hS).op) (Type u) :=
  hasLimitsOfShape_of_essentiallySmall _ _

/-- Limits of commutative rings indexed by the affine objects over an object of the small étale site
exist. -/
instance hasLimitsOfShape_structuredArrow_commRingCat (X : (SmallEtale B S hS)ᵒᵖ) :
    HasLimitsOfShape (StructuredArrow X (inclusion B S hS).op) CommRingCat.{u} :=
  hasLimitsOfShape_of_essentiallySmall _ _

end SmallAffineEtale

namespace SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The presheaf of commutative rings $T \mapsto \Gamma(T, \mathcal{O}_T)$ on the small étale site
is a sheaf. -/
theorem isSheaf_globalFunctions :
    Presheaf.IsSheaf (topology B S hS) ((toScheme B S hS).op ⋙ Scheme.Γ) :=
  Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat.{u} RingCat.{u})
    (structure_isSheaf B S hS)

/-- The small étale site of `S` with the structure sheaf $T \mapsto \Gamma(T, \mathcal{O}_T)$. -/
def ringedTopos : RingedTopos.{u, u + 1, u} where
  C := SmallEtale B S hS
  J := topology B S hS
  O := ⟨(toScheme B S hS).op ⋙ Scheme.Γ, isSheaf_globalFunctions B S hS⟩

end SmallEtale

end AlgebraicGeometry
