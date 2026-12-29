/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphism/Twist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.GluedTwistAlgebra.Assemble
public import Preliminaries.SheavesOnSpaces.ModuleHomGlue.Restrict
public import SchemeTheory.ConstructionsOfSchemes.Morphism.ChartPullback
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompTwistMap.Generic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompTwistMap.Fibre
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Glue
public import SchemeTheory.ConstructionsOfSchemes.TwistUnique.Basic
import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.Pullback

/-!
# Tag 07ZG, assertion (3): the maps on twists

Let `ψ : A ⟶ B` be a homomorphism of quasi-coherent graded `𝒪_S`-algebras, let `U(ψ)` be the open
of `Proj_S(B)` on which it induces a morphism and let `r_ψ : U(ψ) ⟶ Proj_S(A)` be that morphism.
Tag 07ZG's third assertion attaches to `ψ` a map

`θ_n : r_ψ^* 𝒪_{Proj_S(A)}(n) ⟶ 𝒪_{Proj_S(B)}(n)|_{U(ψ)}`

for every `n : ℤ`, described on the piece of `U(ψ)` over an affine open `U` of the base by the
absolute comparison map of Tag 01MY for `ψ_U`.

This file writes the affine-local description down and proves that it determines `θ_n`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjMapTwist.localApp_eq_of_refine`: **local data on a cover whose
  overlaps are covered by members below both, compatible for nested pairs, satisfy the
  compatibility hypothesis of
  `DCAG.AlgebraicGeometry.ModuleHomGlue.existsUnique_hom_of_restrict_cover` for every pair.**

## The route

The source of `θ_n` is an inverse image along `r_ψ` and the target an inverse image along the
inclusion of `U(ψ)`, so over the piece of `U(ψ)` over an affine open `U` of the base both become
inverse images along the two legs of Tag 07ZG's defining square for `r_ψ`:
`DCAG.AlgebraicGeometry.RelativeProjMap.homOfLE_comp_relativeMapHom` factors the inclusion of the
piece followed by `r_ψ` through the absolute morphism of Tag 01MY and the chart of `Proj_S(A)`, and
`AlgebraicGeometry.Scheme.Hom.isoImage_inv_ι` factors the inclusion of the piece followed by the
inclusion of `U(ψ)` through the inclusion of the absolute domain of definition and the chart of
`Proj_S(B)`. Pseudofunctoriality of the inverse image turns each factorization into an
identification, and the chart identifications of Tag 01NR replace the inverse image of a relative
twist along a chart by the absolute twist on that chart. What is left between the two is exactly
the source and target of Tag 01MY's comparison map for `ψ_U`.

Uniqueness is then the separation half
`DCAG.AlgebraicGeometry.Tag07ZGTwistLocality.twistMap_ext`: the pieces cover `U(ψ)`, so a
morphism of sheaves of modules on `U(ψ)` is determined by its restrictions to them, and the
restriction along an open immersion is the inverse image by
`AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback`.

## Implementation notes

The inclusion of the piece over `U` into `U(ψ)` is composed with `r_ψ` and with the inclusion of
`U(ψ)` into factorizations that both begin with the *inverse* of
`AlgebraicGeometry.Scheme.Hom.isoImage`, rather than with the identification of the piece with the
absolute domain of definition in the other direction. That keeps `chartSourceIso` and
`chartTargetIso` composites of components of the pseudofunctoriality isomorphisms and of the chart
identification, with no inverse of a functor image to cancel; the price is that the affine-local
comparison map is the inverse image of Tag 01MY's `θ` along an isomorphism of schemes rather than
`θ` itself.

## How the two chart identifications are compared

`ChartData` carries one identification per chart and no relation between two of them. The relation
is recovered from the glueing datum the identifications come from, and the passage between the
inverse-image side — where the identifications live and where the sections carry no description —
and the direct-image side — where a section over an open of the relative Proj *is* a section over
its inverse image — is the adjunction.

* `DCAG.AlgebraicGeometry.PushforwardCocycle.transpose_cocycle` turns the composition law on the
  inverse-image side into one on the direct-image side, and the transpose is a bijection, so the
  implication can be run backwards: the identity of the two transposes *is* the identity of the
  two morphisms out of the inverse image.
* The transpose of a chart identification is `chartTheta`, the restriction unit followed by the
  direct image of Tag 01NR's identification; over an open inside the inverse image of the affine
  open it acts by Stacks 00AL's comparison map `relativeChartSections`.
* The transpose of Tag 01NO's twist isomorphism, pushed forward, is
  `DCAG.AlgebraicGeometry.ChartTransRelativeProj.pushNested`, whose action on sections is
  `cmpNested`.
* Stacks 00AL's comparison maps at two charts differ by the glueing datum's transition, which for
  the glued twists is `DCAG.AlgebraicGeometry.ChartTransRelativeProj.cmpGen`. Over a *nested*
  pair of affine opens of the base that glued comparison is the *nested* one, by the nested
  cocycle of Tag 01MZ: `cmpGen_agreeOn_cmpNested`.

## Where the existence of `θ_n` is

**The existence of `θ_n` is not proved in this file.** The pieces of `U(ψ)` cover it and the
affine-local comparison maps above are the local data, so what is owed is their agreement on
overlaps, which `DCAG.AlgebraicGeometry.RelativeProjMap.chartImage_inf_eq_iSup` reduces to the
case of a nested pair `T ⊆ U` of affine opens of the base, and that nested agreement at the
absolute level is `twistMapAt_nested`. The glueing machinery is here too:
`localApp_eq_of_refine` turns the nested compatibility into the compatibility hypothesis of
`DCAG.AlgebraicGeometry.ModuleHomGlue.existsUnique_hom_of_restrict_cover` for an arbitrary pair,
for exactly the refinement `chartImage_inf_eq_iSup` supplies.

The nested agreement of the affine-local comparison maps themselves is
`DCAG.AlgebraicGeometry.RelativeProjMapTwist.relativeTwistChart_nested` in
`StacksFrontier/AlgebraicGeometry/Morphism/TwistGlue.lean`, and `θ_n` is
`DCAG.AlgebraicGeometry.RelativeProjMapTwist.relativeTwistMap` in
`StacksFrontier/AlgebraicGeometry/Morphism/TwistExists.lean`, where it is glued from the local data.

**The two halves of that agreement must name the comparison map of the restriction
`Γ(U, A) ⟶ Γ(T, A)` the same way, because identifying the two available spellings exceeds the
kernel's budget.**
`chartTwistIso_hom_eq` names it
`DCAG.AlgebraicGeometry.ProjInclusionTwist.projInclusionTwistIso`, whose six factors are written
with the bundle spellings `(projMapData …).hom` and `(projMapData …).twistMap n`, while
`twistMapAt_nested` names it `twistMapAt` of `DCAG.AlgebraicGeometry.ProjTwistCompare.twistMap`,
written with `mapHom` and `twistMap`. The two spellings are equal by
`DCAG.AlgebraicGeometry.ProjTwistCompare.projMapData_hom` and `projMapData_twistMap`, both
`rfl`, and converting the two *composites* into one another is not available: asked for by `rfl`
after `DCAG.AlgebraicGeometry.ProjInclusionTwist.projInclusionTwistMap_eq`, and asked for
through `simp only` with those two equations, the kernel exceeds its deterministic budget both
ways. `StacksFrontier/AlgebraicGeometry/ProjInclusionTwist/Legs.lean` builds the comparison in the
`mapHom`/`twistMap` spelling instead of converting into it, by taking the translation at the level
of variables; `DCAG.AlgebraicGeometry.RelativeProjMapTwist.chartTwistIso_hom_eq_twistMapAt` is the
two-chart compatibility with Tag 01NO's comparison map replaced by `twistMapAt` at the legs
`DCAG.AlgebraicGeometry.RelativeProj.projInclusionMap` and the identity, so both halves name
it the same way.

**The pseudo-naturality of the comparison maps in their leg is proved here.** The comparison map
of the restriction appears in `twistMapAt_nested` at a leg out of `U(ψ_T)` and in
`chartTwistIso_hom_eq_twistMapAt` at a leg out of `Proj Γ(T, A)`, and the first leg is the second
precomposed with `mapHom (A.grading T) (B.grading T) (ψ.sectionHom T)`, since the inclusion of a
domain of definition is a monomorphism. Conjugating the two-chart compatibility into the piece
over `T` therefore asks for the inverse image along a morphism of a comparison map at a leg, which
is the comparison map at the composed leg conjugated by the pseudofunctoriality isomorphisms. That
is `twistMapAt_comp_leg`, whose content is
`AlgebraicGeometry.Scheme.Modules.pseudofunctor_associativity` read at a module together with the
naturality of the pseudofunctoriality identification; `pullback_three_comp_leg` is the companion
for a morphism out of an inverse image whose target is not itself an inverse image, which is the
shape of a chart identification, and `three_comp_leg_nested` assembles the two into the whole
nested compatibility — all at the level of variables.

**The transport of the two-chart compatibility to the legs out of a piece of `U(ψ)` is
`DCAG.AlgebraicGeometry.RelativeProjMapTwist.chartTwistIso_hom_nested`.** The general transport,
abstracting over the two projective spectra as *schemes*, cannot be instantiated at a concrete
pair of affine opens of the base: each instance asks the kernel to check
`DCAG.AlgebraicGeometry.ProjTwistCompare.twistingSheaf (A.grading T) n` at the type
`(AlgebraicGeometry.Proj (A.grading T)).Modules` once for every sheaf of modules it abstracts
over, the kernel carries no reducibility attributes, and unfolding `AlgebraicGeometry.Proj` that
often exceeds its deterministic budget although elaboration succeeds. The substitution is
therefore taken **once, at the level of variables**, in `three_comp_leg_nested_proj`, which is
`three_comp_leg_nested` with the two spectra, the domain of definition and the two absolute twists
put in; every concrete instance is then a substitution and demands no conversion.

**The agreement of the affine-local comparison maps themselves is proved in the sibling file.**
`relativeTwistChart` is Tag 01MY's `θ` for `ψ_U` conjugated by `chartSourceIso` and
`chartTargetIso`, and each of those is the three-factor transport of a chart identification
followed by the pseudofunctoriality identifications of the two legs of the defining square;
`chartTwistIso_hom_nested` read for `A` and for `B` through that conjugation, with
`twistMapAt_nested` spliced between them, is the nested agreement, and the glueing from there is
`localApp_eq_of_refine` and
`DCAG.AlgebraicGeometry.ModuleHomGlue.existsUnique_hom_of_restrict_cover`.

**The affine opens of the base are indexed by `AlgebraicGeometry.Scheme.affineOpens` from
`chartTwistIso` onwards**, the same spelling as the glueing layer of the chart identifications,
because converting a statement of the size of the two-chart compatibility between that spelling
and `DCAG.AlgebraicGeometry.RelativeProjMapDomain.AffineOpen` costs the whole deterministic
budget. The declarations above `chartTwistIso` keep the second spelling, where no projection of
the affine open occurs inside a statement and the two are interchangeable for free.

## Implementation notes

The elaboration budget at this instance is the binding constraint, and the following facts shape
the proofs below.

* **A statement about a `TopCat.Sheaf.LocalModuleEquiv`'s `naturality` cannot be reached at these
  comparisons**, neither by projecting it nor by instantiating a generic naturality lemma at the
  concrete comparison: both exhaust the recursion limit, as
  `library/SchemeTheory/ConstructionsOfSchemes/ChartTransNonNested/RelativeProj.lean` already
  records. Every
  cover argument below therefore goes through the generic `agreeOn_of_cover` and
  `isComposite_of_cover`, whose conclusions are applications of `AgreeOn` and `IsComposite` and
  never mention a component.
* **The identification of the pieces of Tag 01NR's twist datum with Tag 01NO's glued twists is a
  chain of delta steps through every structure literal the datum is assembled from.** It is
  survivable in a *statement* and not in a proof term matched against a goal. It is therefore
  taken once, in `toGluedSection`, and every statement downstream is phrased in the vocabulary of
  `relativeChartSections`, which is built from it.
* **`AlgebraicGeometry.Scheme.affineOpens` and
  `DCAG.AlgebraicGeometry.RelativeProjMapDomain.AffineOpen` are the same subtype spelled two
  ways**, and the second is an `abbrev` while the first goes through a semireducible `def`.
  Reconciling them is cheap inside a statement and expensive when a proof term's type is matched
  against a goal, so each layer below uses **one** spelling throughout: the glueing layer the
  first, and the layer of `chartTwistIso` the second.
* **A rewrite whose pattern leaves the module of a component of `pullbackComp` or `pullbackCongr`
  to be inferred does not fire**, because `DCAG.AlgebraicGeometry.ProjTwistCompare.twistingSheaf`
  is not spelled at the type `(AlgebraicGeometry.Proj 𝒜).Modules` and the metavariable cannot be
  assigned without unfolding `AlgebraicGeometry.Proj`. The congruence cancellations below are
  therefore applied with the module supplied explicitly, and the sections they are used in make
  `AlgebraicGeometry.Proj` locally reducible at implicit transparency.
* **A congruence isomorphism's equation is passed as an argument rather than written
  `a.trans b.symm`.** With the composite equation spelled out in the statement, the rewrite has to
  solve the proof term `Eq.trans ?a (Eq.symm ?b)` by unification, and proof irrelevance discharges
  it without assigning the metavariables; the rewrite then fails on a pattern that is present.

## References

* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01MZ](https://stacks.math.columbia.edu/tag/01MZ)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 00AL](https://stacks.math.columbia.edu/tag/00AL)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared
open DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistCompare
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjTwists
open DCAG.AlgebraicGeometry.RelativeProjMapDomain
open DCAG.AlgebraicGeometry.RelativeProjMap

namespace DCAG.AlgebraicGeometry.RelativeProjMapTwist

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

universe u

variable {S : Scheme.{u}} {A B : SheafGradedAlgebra S}

/-! ### The two factorizations of the inclusion of a piece -/

variable (ψ : SheafGradedAlgebraHom A B)

/-! ### Local data compatible on refinements glue -/

section Refine

open DCAG.AlgebraicGeometry.ModuleHomGlue

variable {Y : Scheme.{u}}

/-- **The compatibility hypothesis of
`DCAG.AlgebraicGeometry.ModuleHomGlue.existsUnique_hom_of_restrict_cover` follows from its
nested case**, for a cover whose pairwise overlaps are covered by members below both.

The hypothesis of that theorem is an equality of maps on the sections of the source over an open
of the base scheme seen by two members of the cover. Here that open is covered by the opens it
has in common with the members refining both, the target is a sheaf, and on each of those the two
maps are the map of the refining member, by the nested case. The passage from the open to the
smaller ones is `DCAG.AlgebraicGeometry.ModuleHomGlue.localApp_map`, and the separation is the
sheaf axiom for the target in the form
`TopCat.Sheaf.eq_of_locally_eq_of_isSheafPresheaf`.

**The nested case is taken with respect to an arbitrary relation `R` on the index, not with
respect to the containment of the images.** For the covering of `U(ψ)` by its pieces the two are
not the same: the piece over an affine open `T` of the base is `U(ψ) ⊓ p⁻¹(T)`, so one piece is
contained in another whenever `U(ψ)` does not meet the difference of the two affine opens, while
the agreement of the chart-local comparison maps is available only for a genuine inclusion
`T ⊆ U` of affine opens of the base. The containment of the images is nowhere used below, so `R`
is left free and the refinement supplies it. -/
public theorem localApp_eq_of_refine {ι : Type u} {Z : ι → Scheme.{u}}
    (g : ∀ i, Z i ⟶ Y) [∀ i, IsOpenImmersion (g i)] {M N : Y.Modules}
    (Θ : ∀ i, M.restrict (g i) ⟶ N.restrict (g i))
    {κ : ι → ι → Type u} (rf : ∀ i j, κ i j → ι) (R : ι → ι → Prop)
    (hrf₁ : ∀ (i j : ι) (k : κ i j), R i (rf i j k))
    (hrf₂ : ∀ (i j : ι) (k : κ i j), R j (rf i j k))
    (hcov : ∀ i j : ι, g i ''ᵁ (⊤ : (Z i).Opens) ⊓ g j ''ᵁ (⊤ : (Z j).Opens) ≤
      ⨆ k : κ i j, g (rf i j k) ''ᵁ (⊤ : (Z (rf i j k)).Opens))
    (hnest : ∀ (i j : ι), R i j →
      ∀ (V : Y.Opens) (W₁ : (Z i).Opens) (W₂ : (Z j).Opens)
        (h₁ : g i ''ᵁ W₁ = V) (h₂ : g j ''ᵁ W₂ = V),
        localApp (g i) (Θ i) h₁ = localApp (g j) (Θ j) h₂)
    (i j : ι) (W₁ : (Z i).Opens) (W₂ : (Z j).Opens) (V : Y.Opens)
    (h₁ : g i ''ᵁ W₁ = V) (h₂ : g j ''ᵁ W₂ = V) :
    localApp (g i) (Θ i) h₁ = localApp (g j) (Θ j) h₂ := by
  have hVi : V ≤ g i ''ᵁ (⊤ : (Z i).Opens) := h₁ ▸ Scheme.Hom.image_mono (g i) le_top
  have hVj : V ≤ g j ''ᵁ (⊤ : (Z j).Opens) := h₂ ▸ Scheme.Hom.image_mono (g j) le_top
  have hc : V ≤ ⨆ k : κ i j, V ⊓ g (rf i j k) ''ᵁ (⊤ : (Z (rf i j k)).Opens) := by
    rw [← inf_iSup_eq]
    exact le_inf le_rfl ((le_inf hVi hVj).trans (hcov i j))
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  refine TopCat.Sheaf.eq_of_locally_eq_of_isSheafPresheaf N.isSheaf
    (fun k : κ i j => V ⊓ g (rf i j k) ''ᵁ (⊤ : (Z (rf i j k)).Opens))
    (fun _ => inf_le_left) hc fun k => ?_
  have hk : V ⊓ g (rf i j k) ''ᵁ (⊤ : (Z (rf i j k)).Opens) ≤ V := inf_le_left
  have pi := image_preimage_eq_self (g i) (hk.trans hVi)
  have pj := image_preimage_eq_self (g j) (hk.trans hVj)
  have pr := image_preimage_eq_self (g (rf i j k)) (inf_le_right :
    V ⊓ g (rf i j k) ''ᵁ (⊤ : (Z (rf i j k)).Opens) ≤ _)
  refine Eq.trans (localApp_map (g i) (Θ i) h₁ pi hk s).symm (Eq.trans ?_
    (localApp_map (g j) (Θ j) h₂ pj hk s))
  refine Eq.trans (congrArg (fun φ => φ (M.presheaf.map (homOfLE hk).op s))
    (hnest i (rf i j k) (hrf₁ i j k) _ _ _ pi pr)) ?_
  exact congrArg (fun φ => φ (M.presheaf.map (homOfLE hk).op s))
    (hnest j (rf i j k) (hrf₂ i j k) _ _ _ pj pr).symm

end Refine

end DCAG.AlgebraicGeometry.RelativeProjMapTwist

end
