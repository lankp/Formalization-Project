/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleHomSheafGlue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Presheaf.InternalHomSections
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleEssentialImage

/-!
# Gluing morphisms of modules on the small étale site out of the internal hom

Stacks 03EM says that the internal hom `𝓗om_𝒪(𝓕, 𝒢)` of a sheaf of modules is again a sheaf.  On
a site whose objects cover the final object this turns into a gluing principle: a compatible
family of local morphisms `𝓕|_{X i} ⟶ 𝒢|_{X i}` extends uniquely to `𝓕 ⟶ 𝒢`, and a compatible
family of local isomorphisms is an isomorphism.  **This file supplies that principle on the small
étale site of a scheme**, and reads off from it the last paragraph of the proof of
Stacks 03DX (2) at `τ = étale`: a quasi-coherent `𝒪_S`-module `𝓕` together with isomorphisms
`𝓕^a|_{X i} ≅ 𝒢|_{X i}` agreeing over the products `X i × X j` exhibits `𝒢` as an `𝓕^a`.

Compatibility is Mathlib's `CategoryTheory.Presheaf.FamilyOfElementsOnObjects.IsCompatible`, which
quantifies over every object mapping into two members of the family; the source of Stacks 03DX
instead checks the agreement over the fibre products `X i ×_S X j`, which on the small étale site
are the binary products of the site, every object of it being étale over `S`.  The two conditions
agree because every pair of morphisms into two members factors through their product.

## Main definitions

* `AlgebraicGeometry.SmallEtale.commStructurePresheaf`: the structure sheaf of the small étale
  site of `S`, valued in commutative rings.

## Implementation notes

Nothing here carries a `stacks` attribute.  Stacks 03EM is tagged on the general-site statement
`internalHom_isSheaf`, which is what is instantiated below, and the statements about Stacks 03DX
are a step of its proof and not a clause of it: essential surjectivity of `𝓕 ↦ 𝓕^a` still needs
the quasi-coherent `𝓕` and the local isomorphisms to be produced, which is where descent enters.

The commutative-ring-valued structure presheaf is spelled so that forgetting commutativity
returns `AlgebraicGeometry.SmallEtale.structureSheaf` on the nose, `oforget_commStructurePresheaf`
being `rfl`; `AlgebraicGeometry.SmallEtale.commRingStructurePresheaf` of the étale-cohomology
development is the same presheaf written through `AlgebraicGeometry.SmallEtale.toScheme`, for
which that identification needs a rewriting step and no module could be transported for free.

The module universe of the internal hom is `u + 1`: its sections over an object are the morphisms
on the localization of the site there, and those are indexed by the objects of the small étale
site, which form a `Type (u + 1)`.

## References

* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
* [Stacks Project, Tag 04TT](https://stacks.math.columbia.edu/tag/04TT)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u w

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The internal hom on the small étale site -/

/-- **The structure sheaf of the small étale site of `S`, valued in commutative rings.**  An
object is sent to the ring of global functions on its underlying scheme. -/
public noncomputable abbrev commStructurePresheaf : (SmallEtale B S hS)ᵒᵖ ⥤ CommRingCat.{u} :=
  ((inclusion B S hS ⋙ Over.post B.inclusion) ⋙ Over.forget S).op ⋙ Scheme.Γ

end AlgebraicGeometry.SmallEtale

end
