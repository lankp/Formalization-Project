/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/NatIsoSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModule.UnitQuasicoherent
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import SchemeTheory.Descent.AssociatedModule.ObjectRestriction
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence
public import SchemeTheory.Descent.QuasiCoherent.DescentData
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomSections
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import Preliminaries.ModulesOnSites.Sheaf.IteratedSlice
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.Pushforward
public import Preliminaries.ModulesOnSites.Sites.OverMapComp

/-!
# The coherence square of Stacks 03DV, read through the composition of left adjoints

`AlgebraicGeometry.BigFppfOver.associatedModuleObjRestrictNatIso` is the comparison

    `(f^*𝓕)^a ≅ (𝓕^a)|_{(Sch/X)_fppf}`

that Stacks 03DV leaves implicit, and
`AlgebraicGeometry.BigFppfOver.associatedModuleObjRestrictNatIso_comp_of_conjugate` reduces its
compatibility with composition of objects of the big fppf site to the corresponding identity
between the mates.  This file analyses that identity.

Every comparison in the square is an isomorphism between left adjoints, and the three-step
composite that the square equates with the one-step comparison is exactly the pentagon of
`CategoryTheory.Adjunction.leftAdjointCompIso_assoc`: the pullback of modules on schemes along
the structure morphism of `T`, the pullback along the structure morphism of `T'` over the scheme
of `T`, and the associated-module functor of the big fppf site of the scheme of `T'` are three
composable left adjoints, and the three comparisons the square is built from are the comparisons
`CategoryTheory.Adjunction.leftAdjointCompIso` associates to their mates.

## Main results

* `DCAG.Mates.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom` and
  `DCAG.Mates.conjugateIsoEquiv_leftAdjointUniq_ofNatIsoRight`: **the mate of the canonical
  comparison of two left adjoints of functors that are only isomorphic is that isomorphism.**
  Every comparison in the square is built as
  `CategoryTheory.Adjunction.leftAdjointUniq adj₁ (adj₂.ofNatIsoRight e)`, and no mate of such a
  comparison was recorded; this computes it.

## Implementation notes

Nothing here carries a `stacks` attribute: the comparison this file is about is a step
Stacks 03DV leaves implicit and carries no tag of its own.

The square is still not unconditional, and exactly one of the mates that
`AlgebraicGeometry.BigFppfOver.associatedModuleObjRestrictNatIso_comp_of_pentagon` asks for is
not available.  Of the four entries of its pentagon:

* the mate of the contraction of the iterated pullback of modules on schemes is
  `AlgebraicGeometry.Scheme.Modules.conjugateEquiv_pullbackComp_inv` together with
  `DCAG.SheafOfModules.conjugateIsoEquiv_pullbackCongr`;
* the mate of `AlgebraicGeometry.BigFppfOver.associatedModuleObjIso`, through which
  `AlgebraicGeometry.BigFppfOver.associatedModuleObjRestrictNatIso` factors, is
  `DCAG.SheafOfModules.conjugateIsoEquiv_pullbackSquareIso`;
* the mate of the factor of `AlgebraicGeometry.BigFppfOver.associatedModuleObjRestrictIso`
  coming from the reindexing equivalence of Stacks 06WI is the identity, by
  `DCAG.CategoryTheory.conjugateEquiv_leftAdjointUniq_hom`: that factor compares two left
  adjoints of one and the same functor, the twist of
  `DCAG.Mates.conjugateIsoEquiv_leftAdjointUniq_ofNatIsoRight` being trivial there;
* the mate of `AlgebraicGeometry.BigFppfOver.objRestrictComp` is the one that is missing.  It has
  to be taken with respect to `AlgebraicGeometry.BigFppfOver.objRestrictOverPullbackAdjunction`,
  where restriction to an object is the *left* adjoint of `SheafOfModules.overPullback`, so the
  mate of `DCAG.SheafOfModules.overMapCompIso` — a comparison of pushforwards — is a
  comparison of `SheafOfModules.overPullback`s induced by `CategoryTheory.Over.pullbackComp`, and
  no such comparison exists.  With respect to
  `AlgebraicGeometry.BigFppfOver.objRestrictAdjunction` the same obstruction moves to the other
  three entries, whose mates are then not the identity.

Nothing here unfolds `AlgebraicGeometry.BigFppfOver.objRestrict`, which is a reducible
abbreviation whose body is the structure sheaf of the big fppf site: every statement is at the
level of functors and adjunctions, and
`AlgebraicGeometry.BigFppfOver.associatedModuleObjRestrictNatIso_comp_of_pentagon` is proved by
a single application of `DCAG.Mates.trans_assoc_of_conjugate`.

## References

* [Stacks Project, Tag 03DV](https://stacks.math.columbia.edu/tag/03DV)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v₀ v₁ v₂ v₃ v₄ w u₀ u₁ u₂ u₃ u₄ v u

namespace DCAG.Mates

variable {C₀ : Type u₀} {C₁ : Type u₁} {C₂ : Type u₂}
  [Category.{v₀} C₀] [Category.{v₁} C₁] [Category.{v₂} C₂]

/-- **The mate of the canonical comparison of two left adjoints of functors that are only
isomorphic.**  Let `L₁ ⊣ R` and `L₂ ⊣ R₂` be adjunctions and let `e : R₂ ≅ R`.  Transporting the
second adjunction along `e` makes `L₁` and `L₂` left adjoints of one and the same functor, so
`CategoryTheory.Adjunction.leftAdjointUniq` compares them; the mate of that comparison with
respect to the two *untwisted* adjunctions is `e` itself.

`DCAG.CategoryTheory.conjugateEquiv_leftAdjointUniq_hom` is the case `e = Iso.refl`.  The
general case is what computes the mate of every comparison built as
`CategoryTheory.Adjunction.leftAdjointUniq adj₁ (adj₂.ofNatIsoRight e)` — the shape of
`SheafOfModules.pullbackSquareIso`, of `DCAG.SheafOfModules.pullbackCongr` and of
`AlgebraicGeometry.BigFppfOver.associatedModulePullbackIso`, none of whose mates was recorded.
The proof is the naturality of `e` followed by the triangle identity for the second
adjunction. -/
public theorem conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom
    {L₁ L₂ : C₀ ⥤ C₁} {R R₂ : C₁ ⥤ C₀} (adj₁ : L₁ ⊣ R) (adj₂ : L₂ ⊣ R₂) (e : R₂ ≅ R) :
    conjugateEquiv adj₂ adj₁
        (Adjunction.leftAdjointUniq adj₁ (adj₂.ofNatIsoRight e)).hom = e.hom := by
  ext d
  simp only [conjugateEquiv_apply_app]
  rw [← Category.assoc, Adjunction.unit_leftAdjointUniq_hom_app]
  simp only [Adjunction.ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app]
  rw [Category.assoc, ← e.hom.naturality, ← Category.assoc,
    adj₂.right_triangle_components, Category.id_comp]

end DCAG.Mates

end
