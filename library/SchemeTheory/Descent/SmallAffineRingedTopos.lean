/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/SmallAffineRingedTopos.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import SchemeTheory.TopologiesOnSchemes.EtaleCohomology.PointsOtherTopologies.SmallEtale
public import Mathlib.CategoryTheory.Sites.Equivalence
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.BigSites.ZariskiLimits
public import SchemeTheory.TopologiesOnSchemes.SiteStructureSheaf
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.SmallEtaleEssentiallySmall
public import SchemeTheory.TopologiesOnSchemes.AffineRefinement
public import SchemeTheory.TopologiesOnSchemes.Zariski.StandardCovering
public import SchemeTheory.TopologiesOnSchemes.ZariskiTopology.Sites
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismComp
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoiRing

/-!
# The ringed topos of a small affine site

Let `S` be a scheme and let `τ` be either the Zariski or the étale topology. The small affine
site `S_{affine, τ}` — the affine objects of the small site `S_τ`, with the standard `τ`
coverings — is a dense subsite of `S_τ`, so restriction of sheaves along the inclusion is an
equivalence of topoi `Sh(S_{affine, τ}) ⥤ Sh(S_τ)` (Stacks 0F1B and 04HR). Writing `𝒪` for
the structure sheaf `T ↦ Γ(T, 𝒪_T)` of `S_τ` and `𝒪_affine` for its restriction, this file
upgrades that equivalence to an equivalence of *ringed* topoi
`(Sh(S_{affine, τ}), 𝒪_affine) ⟶ (Sh(S_τ), 𝒪)`.

## Main definitions

* `AlgebraicGeometry.SmallZariski.ringedTopos` and
  `AlgebraicGeometry.SmallAffineZariski.ringedTopos`: the two small Zariski sites with their
  structure sheaves of commutative rings, the second being the restriction of the first.
* `AlgebraicGeometry.SmallEtale.ringedTopos` and
  `AlgebraicGeometry.SmallAffineEtale.ringedTopos`: the same for the étale topology.

## Implementation notes

The structure sheaf of a small site is taken with values in `CommRingCat`, since
`AlgebraicGeometry.RingedTopos` does; the sheaf condition is the one already proved for the
`RingCat`-valued presheaf of global functions (Stacks 03DU), transported back along the
limit-reflecting functor `forget₂ CommRingCat RingCat`.

The structure sheaf of the small affine site is *defined* to be the restriction of the
structure sheaf of the small site, which is what the source says it is; the identification of
that restriction with the presheaf of global functions on the affine objects is then true by
definition, and is recorded as
`AlgebraicGeometry.SmallAffineZariski.ringedTopos_O_obj`.

The morphism of topoi takes the restriction functor as its inverse image, and the cocontinuous
partner of restriction as its direct image; the adjunction is Mathlib's
`CategoryTheory.Functor.sheafAdjunctionCocontinuous`, so "the pullback functor is given by
restriction" holds on the nose rather than up to a comparison. The direct image is a right Kan
extension along the inclusion, which exists because the small affine sites are essentially
small.

The structure morphism of the morphism of ringed topoi is the adjunct of the identification
`g⁻¹𝒪 ≅ 𝒪_affine` of `DCAG.Sheaves.ToposPullback.restrictionCommRingIso`: transporting the
ring operations of `𝒪` along restriction gives the ring operations of the restriction of `𝒪`,
and the identification is the identity on underlying sheaves of sets. The morphism of ringed
topoi is an `AlgebraicGeometry.RingedToposHom`, whose structure morphism is the direct-image form
`f♯ : 𝒪 ⟶ g_*𝒪_affine` and whose inverse-image form is derived from it.

## References

* [Stacks Project, Tag 0GZW](https://stacks.math.columbia.edu/tag/0GZW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe u

namespace AlgebraicGeometry

/-! ### The étale case -/

namespace SmallAffineEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The inclusion of the small affine étale site exhibits it as a dense subsite of the small
étale site, by Stacks 04HR. -/
public instance inclusion_isDenseSubsite :
    (inclusion B S hS).IsDenseSubsite (topology B S hS) (SmallEtale.topology B S hS) :=
  (inclusion_isSpecialCocontinuous B S hS).2

/-- Limits of the shape indexed by the affine objects over a given object of the small étale
site exist, because the small affine étale site is essentially small. This is what makes the
right Kan extension along the inclusion — the direct image of the induced morphism of topoi —
exist. -/
public instance hasLimitsOfShape_structuredArrow (X : (SmallEtale B S hS)ᵒᵖ) :
    HasLimitsOfShape (StructuredArrow X (inclusion B S hS).op) (Type u) :=
  hasLimitsOfShape_of_essentiallySmall _ _

/-- The same, for limits of commutative rings. -/
public instance hasLimitsOfShape_structuredArrow_commRingCat (X : (SmallEtale B S hS)ᵒᵖ) :
    HasLimitsOfShape (StructuredArrow X (inclusion B S hS).op) CommRingCat.{u} :=
  hasLimitsOfShape_of_essentiallySmall _ _

end SmallAffineEtale

namespace SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 03DU, small étale structure sheaf.** The presheaf of global functions on the small
étale site of `S`, with values in commutative rings, is a sheaf. -/
public theorem isSheaf_globalFunctions :
    Presheaf.IsSheaf (topology B S hS) ((toScheme B S hS).op ⋙ Scheme.Γ) :=
  Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat.{u} RingCat.{u})
    (structure_isSheaf B S hS)

/-- The small étale site of `S` with its structure sheaf of commutative rings, the sheaf of
global functions `T ↦ Γ(T, 𝒪_T)`. -/
public def ringedTopos : RingedTopos.{u, u + 1, u} where
  C := SmallEtale B S hS
  J := topology B S hS
  O := ⟨(toScheme B S hS).op ⋙ Scheme.Γ, isSheaf_globalFunctions B S hS⟩

end SmallEtale

end AlgebraicGeometry

end
