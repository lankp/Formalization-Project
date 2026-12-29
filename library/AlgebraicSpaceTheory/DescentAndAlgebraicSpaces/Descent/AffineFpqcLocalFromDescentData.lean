/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AffineFpqcLocalFromDescentData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AffineFlatChartCandidate
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.CandidateEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.AffineBaseCoveringSieveStepOne
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.Fpqc.SheafConditionDisjointUnion
public import SchemeTheory.Descent.FpqcAffine
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical
public import SchemeTheory.Descent.DescentDatumCocycleDiagram
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.Fpqc.DescentDataBridge

/-!
# Affineness is fpqc local on the base, from effectivity of descent data alone

`AlgebraicGeometry.Space.isAffineHom_isLocalAtTarget_fpqc` of
`AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal` is the conclusion of
Stacks 041Z —
affineness of morphisms of algebraic spaces over `S` is fpqc local on the base — carrying the
named hypothesis `AlgebraicGeometry.Space.IsEffectiveAffineDescentAlongFpqc`;
`StacksFrontier.AlgebraicGeometry.Descent.AffineFpqcChartDescent` discharges that hypothesis from
the fpqc sheaf condition for algebraic spaces, which is Stacks 0APL; and
`AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.Fpqc.SeparatedAtlas`,
`AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.Fpqc.DescentSizeBound` and
`AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.Fpqc.DescentDataBridge` reduce Stacks
0APL to Stacks
0APK, in two interchangeable shapes.

**This file composes that chain**, so that the conclusion of Stacks 041Z is available from a
single hypothesis in each of the shapes in which a prover might supply it: the fpqc sheaf
condition itself, the bespoke descent conclusion of Stacks 0APK, and effectivity of descent data
in the vocabulary of `AlgebraicGeometry.DescentDatum` — over a morphism of the site, over a
morphism of affine schemes, and over an arbitrary morphism of schemes. Nothing beyond that
hypothesis is used —
in particular the four other tags that Stacks 041Z cites in its proof, Stacks 0245, 02L5, 041Y
and 041J, are all discharged upstream — so these statements record, machine-checkably, that the
residue of Stacks 041Z in this development is Stacks 0APK and nothing else.

## Main definitions

There are no new definitions, structures or classes, and no new named hypothesis is coined.
Each of the hypotheses below is quoted from the declaration that consumes it, so that the
statements differ only in which already-recorded shape of the residue they take.

## Main results

* `AlgebraicGeometry.IsAlgebraicSpace.isSheaf_fpqc_of_legs_of_restrictOpen`: **the conclusion of
  Stacks 0APL — not of Stacks 041Z — from the three obligations that remain of Stacks 0APK.**
  The fpqc sheaf condition for an algebraic space over `S`, from `hlegs`, `hrestrict` and
  `hglueing` alone, the coassociativity obligation of the earlier four-obligation reduction
  having been discharged.

## Implementation notes

*Why the fpqc sheaf condition cannot be avoided.* The source's own proof invokes it: having
descended the affine `X' → Z'` to an affine `Y → Z` and obtained the comparison isomorphism
`ψ : Z' ×_Z Y → X'`, it reads `ψ` as a section of `X` over `Z' ×_Z Y` and amalgamates it over
the one-member fpqc covering `{Z' ×_Z Y → Y}` by Stacks 0APL. The formalization reaches the
same point from the other side: in
`AlgebraicGeometry.Space.presheaf_pullback_snd_of_isPullback_of_invariant_of_fpqc` every step
but the last consumes only the sheaf conditions of *representable* presheaves, which are
unconditional at the fpqc topology by
`AlgebraicGeometry.BigFppfOver.isSheaf_fpqc_yoneda_obj`; the last step turns local bijectivity
of the comparison morphism into invertibility, and its *injectivity* half is likewise
unconditional, through `AlgebraicGeometry.IsAlgebraicSpace.isSeparatedFor_fpqc`. What is left is
the amalgamation of a compatible family on an fpqc covering, for the algebraic space
`X ×_Y h_a`. The covering in question is a one-member faithfully flat quasi-compact covering of
an affine object by an affine object, which is exactly the case to which
`AlgebraicGeometry.IsAlgebraicSpace.isSheaf_fpqc_of_isSheafFor_singleton_affine` reduces Stacks
0APL; so the hypothesis of the first statement below is not a convenient over-approximation of
what the argument needs, and weakening it to that single case would gain nothing.

*Why five statements and not one.* The five hypotheses are related by implications that are
already proved elsewhere, so each statement below is a corollary of the one before it. They are
all kept because they are the five shapes in which a proof of Stacks 0APK can arrive: a
scheme-theoretic descent conclusion in the shape the middle paragraph of Stacks 0APL produces
its input (the second), effectivity of a descent datum relative to a morphism of the site (the
third), effectivity of a descent datum relative to a morphism of *affine* schemes (the
fourth), effectivity of a descent datum relative to an arbitrary morphism of schemes (the
fifth), and — for a prover who closes Stacks 0APL by a route that does not pass through Stacks
0APK at all — the sheaf condition itself (the first).

Each statement is therefore strictly weaker than the one before it, the fifth most of all. The
fourth is the one this development can actually reach, because the reduction of Stacks 0APK in
`StacksFrontier.AlgebraicGeometry.Descent.DescentDatumResidue` needs an affine base; the fifth is
kept because it is the only one whose hypothesis mentions no part of the big fppf site *and*
places no condition on the base: Stacks 0APK belongs to the chapter on more on groupoids, which
knows nothing of the site of Stacks 021R, so a proof of it will be stated for a morphism of
schemes. The three site-shaped hypotheses above would each need that proof to be re-expressed
before it could be used; the last two consume it as it stands.

*Why the last two statements are here and not in a file of their own.* They need both
`AlgebraicGeometry.IsAlgebraicSpace.isSheaf_fpqc_of_isEffective_affine_indQuasiAffine`, of
`AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.Fpqc.DescentDataBridge`, and
`AlgebraicGeometry.DescentDatum.isEffective_of_legs_of_restrictOpen`, of
`SchemeTheory.Descent.DescentDatumCocycleDiagram`, and this is the file which
already imports the first and has no importer of its own, so joining the two costs nothing
downstream. The second import is the only change to the five statements above.

*What the join measures.* The reduction of Stacks 0APK states its three obligations for one
descent datum with the affineness, flatness, surjectivity, quasi-compactness and
ind-quasi-affineness in scope as instances; the statement it has to feed quantifies over every
such morphism and datum with those as explicit arguments. That the obligations transport across
that change of quantification with no coercion is what the join records, and no search over
names can see it.

*Nothing is tagged.* Every statement here carries a hypothesis which no declaration of this
repository discharges, so none of them is Stacks 041Z or Stacks 0APL: a hypothesis-carrying
statement under the tag of an unconditional one would misreport the state of the development.
The tag belongs on the instance which Stacks 041Z states, once Stacks 0APK is proved; at
that point each of these is one application away from it.

## References

* [Stacks Project, Tag 041Z](https://stacks.math.columbia.edu/tag/041Z)
* [Stacks Project, Tag 0AP4](https://stacks.math.columbia.edu/tag/0AP4)
* [Stacks Project, Tag 0APK](https://stacks.math.columbia.edu/tag/0APK)
* [Stacks Project, Tag 0APL](https://stacks.math.columbia.edu/tag/0APL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.IsAlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}}
variable {hS : B.Contains S} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **The conclusion of Stacks 0APL from the three remaining obligations of Stacks 0APK.**
Suppose that for every surjective flat quasi-compact morphism `g : T' ⟶ T` of affine schemes and
every descent datum `D` relative to `g` whose scheme over `T'` is ind-quasi-affine, the three
obligations `hlegs`, `hrestrict` and `hglueing` of
`AlgebraicGeometry.DescentDatum.isEffective_of_legs_of_restrictOpen` hold. Then every algebraic
space over `S` is a sheaf for the fpqc topology of the big fppf category over `S`.

This is the *existence* half of Stacks 0APL reduced to those three obligations: the uniqueness
half is unconditional already, as `AlgebraicGeometry.IsAlgebraicSpace.isSeparatedFor_fpqc`. The
proof is
`AlgebraicGeometry.IsAlgebraicSpace.isSheaf_fpqc_of_isEffective_affine_indQuasiAffine` fed by
`AlgebraicGeometry.DescentDatum.isEffective_of_legs_of_restrictOpen`, so the whole content is
that the obligations survive the change of quantification; the elaborator checks the quotation.

The three hypotheses are byte-identical to those of
`AlgebraicGeometry.Space.isAffineHom_isLocalAtTarget_fpqc_of_legs_of_restrictOpen`, so one
supplier of them discharges both this statement and the conclusion of Stacks 041Z.

`hglueing` is [Stacks, Tag 0AP4](https://stacks.math.columbia.edu/tag/0AP4). `hrestrict` is
asked only at the named transition algebra
`AlgebraicGeometry.DescentDatum.descentAlgebraTransition`, not at an arbitrary subalgebra
carrying a pushout square: that weaker shape cannot be discharged, because every route to it
needs the subalgebra to be syntactically the invariants, and the implementation notes of
`SchemeTheory.Descent.DescentInvariantsProjections` say so.

None of the three is vacuously satisfied. The family quantified over is inhabited, by
`AlgebraicGeometry.exists_isAffine_descentDatum_isIndQuasiAffineHom`; and the conclusions of
`hrestrict` and `hglueing` are met by every canonical descent datum, by
`AlgebraicGeometry.DescentDatum.isEffective_restrictOpen_and_isEffective_of_canonical`, so
neither asks for something absurd. No such witness is offered for `hlegs`.

**This is not Stacks 0APL and carries no tag**, since all three hypotheses are open; the tag
belongs on the eventual unconditional sheaf condition whose only hypothesis is `hF`. -/
theorem isSheaf_fpqc_of_legs_of_restrictOpen (hF : IsAlgebraicSpace B S hS F)
    (hlegs : ∀ {T T' : Scheme.{u}} {g : T' ⟶ T} (D : DescentDatum g) [IsAffine T]
      [IsAffine T'] [Flat g] [Surjective g] [QuasiCompact g]
      [IsIndQuasiAffineHom D.over.hom]
      (E : Set D.over.left) {I : Type u} [Nonempty I] (U : I → D.over.left.Opens)
      (_hU : ∀ i, IsCompact (U i : Set D.over.left))
      (_hE : E = ⋂ i, (U i : Set D.over.left)) (hEinv : D.IsTransitionInvariantSet E)
      (W : D.over.left.Opens) (_hWinv : D.IsTransitionInvariant W)
      (_hWE : (W : Set D.over.left) ⊆ E),
      (Spec.map (Scheme.sectionsRingOnSubsetMap (pullback.fst (D.over.hom ≫ g) g) E
            (⇑(pullback.fst (D.over.hom ≫ g) g) ⁻¹' E) (Set.Subset.refl _) ≫
          (D.transitionSectionsIso E
            (D.subset_preimage_transitionPullbackIso_hom_of_invariantSet E hEinv)
            (D.subset_preimage_transitionPullbackIso_inv_of_invariantSet E hEinv)).hom)).base ⁻¹'
          subsetΓSpecImage D.over.left E (W : Set D.over.left) =
        (Spec.map (Scheme.sectionsRingOnSubsetMap (pullback.snd g (D.over.hom ≫ g)) E
            (⇑(pullback.snd g (D.over.hom ≫ g)) ⁻¹' E) (Set.Subset.refl _))).base ⁻¹'
          subsetΓSpecImage D.over.left E (W : Set D.over.left))
    (hrestrict : ∀ {T T' : Scheme.{u}} {g : T' ⟶ T} (D : DescentDatum g) [IsAffine T]
      [IsAffine T'] [Flat g] [Surjective g] [QuasiCompact g]
      [IsIndQuasiAffineHom D.over.hom]
      (E : Set D.over.left)
      [Algebra ↥Γ(T, ⊤) ↥Γ(T', ⊤)] [Algebra ↥Γ(T, ⊤) ↥(D.over.left.sectionsRingOnSubset E)]
      [Algebra ↥Γ(T', ⊤) ↥(D.over.left.sectionsRingOnSubset E)]
      [IsScalarTower ↥Γ(T, ⊤) ↥Γ(T', ⊤) ↥(D.over.left.sectionsRingOnSubset E)]
      (hRA : CommRingCat.ofHom (algebraMap ↥Γ(T, ⊤) ↥Γ(T', ⊤)) = g.appTop)
      (hRC : CommRingCat.ofHom (algebraMap ↥Γ(T, ⊤) ↥(D.over.left.sectionsRingOnSubset E)) =
        (D.over.hom ≫ g).appTop ≫ D.over.left.topToSubset E)
      (hAC : CommRingCat.ofHom (algebraMap ↥Γ(T', ⊤) ↥(D.over.left.sectionsRingOnSubset E)) =
        D.over.hom.appTop ≫ D.over.left.topToSubset E)
      [QuasiSeparatedSpace D.over.left] {I : Type u} [Nonempty I] (U : I → D.over.left.Opens)
      (hU : ∀ i, IsCompact (U i : Set D.over.left)) (hE : E = ⋂ i, (U i : Set D.over.left))
      (h₁ : (⇑(pullback.fst (D.over.hom ≫ g) g) ⁻¹' E) ⊆
        ⇑D.transitionPullbackIso.hom ⁻¹' (⇑(pullback.snd g (D.over.hom ≫ g)) ⁻¹' E))
      (h₂ : (⇑(pullback.snd g (D.over.hom ≫ g)) ⁻¹' E) ⊆
        ⇑D.transitionPullbackIso.inv ⁻¹' (⇑(pullback.fst (D.over.hom ≫ g) g) ⁻¹' E))
      (W : D.over.left.Opens) (hWinv : D.IsTransitionInvariant W)
      (_hWE : (W : Set D.over.left) ⊆ E)
      (W₀ : (Spec (CommRingCat.of ↥(ModuleCat.descentInvariants ↥Γ(T, ⊤) ↥Γ(T', ⊤)
          ↥(D.over.left.sectionsRingOnSubset E)
          (D.descentAlgebraTransition E hRA hRC hAC U hU hE h₁ h₂)))).Opens)
      (_hW₀ : ((Spec.map (CommRingCat.ofHom (algebraMap
            (ModuleCat.descentInvariants ↥Γ(T, ⊤) ↥Γ(T', ⊤)
              ↥(D.over.left.sectionsRingOnSubset E)
              (D.descentAlgebraTransition E hRA hRC hAC U hU hE h₁ h₂))
            ↥(D.over.left.sectionsRingOnSubset E))) ⁻¹ᵁ W₀ :
            (Spec (CommRingCat.of ↥(D.over.left.sectionsRingOnSubset E))).Opens) :
          Set (Spec (CommRingCat.of ↥(D.over.left.sectionsRingOnSubset E)))) =
        subsetΓSpecImage D.over.left E (W : Set D.over.left)),
      DescentData.IsEffective (D.restrictOpen W hWinv))
    (hglueing : ∀ {T T' : Scheme.{u}} {g : T' ⟶ T} (D : DescentDatum g) [IsAffine T]
      [IsAffine T'] [Flat g] [Surjective g] [QuasiCompact g]
      [IsIndQuasiAffineHom D.over.hom],
      (∀ v : D.over.left, ∃ (W : D.over.left.Opens) (hW : D.IsTransitionInvariant W),
        v ∈ W ∧ DescentData.IsEffective (D.restrictOpen W hW)) →
      DescentData.IsEffective D) :
    Presheaf.IsSheaf
      ((Scheme.fpqcPrecoverage.comap (BigFppfOver.toScheme B S hS)).toGrothendieck) F :=
  hF.isSheaf_fpqc_of_isEffective_affine_indQuasiAffine
    fun _g _hT _hT' _hs _hfl _hqc D _hiqa =>
      D.isEffective_of_legs_of_restrictOpen (hlegs D) (hrestrict D) (hglueing D)

end AlgebraicGeometry.IsAlgebraicSpace

end
