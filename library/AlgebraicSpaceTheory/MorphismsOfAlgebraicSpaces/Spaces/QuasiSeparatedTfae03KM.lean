/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiSeparatedTfae03KM.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.Dimension
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria

/-!
# Quasi-separatedness of a morphism of algebraic spaces from its representable base changes

Quasi-compactness of a morphism of algebraic spaces over `S` is the assertion that every base
change along a morphism from a quasi-compact algebraic space has quasi-compact source, so
quasi-separatedness of `f : X ⟶ Y` — quasi-compactness of its relative diagonal — is a
statement quantified over *all* quasi-compact algebraic spaces mapping to `X ×_Y X`. The
results below reduce that quantification to the representable test objects with compact total
space, and deduce from it the implication (2) ⇒ (1) of Stacks 03KM, part (3): a morphism all of
whose representable base changes are quasi-separated is quasi-separated.

## Main results

* `AlgebraicGeometry.Space.isQuasiCompact_of_forall_isQuasiCompactSpace_pullback`: a morphism of
  presheaves is quasi-compact as soon as its base changes along morphisms from representable
  presheaves with compact total scheme have quasi-compact source.
* `AlgebraicGeometry.Space.isQuasiCompact_of_presheaf`: a representable morphism all of whose
  represented base changes are quasi-compact morphisms of schemes is quasi-compact in the sense
  of Stacks 03HE. This is the bridge from the relative morphism property
  `CategoryTheory.MorphismProperty.presheaf` to the ∀-over-quasi-compact-spaces predicate.

## Implementation notes

`AlgebraicGeometry.Space.IsQuasiCompactSpace` asks only for *some* surjective étale chart with
compact total scheme, so it is inherited along a surjective étale morphism of presheaves: that
is what makes the reduction to representable test objects possible. Given a quasi-compact
algebraic space `Z` with chart `c : yoneda.obj W ⟶ Z` and a morphism `k : Z ⟶ G`, the
comparison `(yoneda.obj W) ×_G F ⟶ Z ×_G F` is a base change of `c`, hence again surjective and
étale, and a compact chart of its source is a compact chart of its target. No fppf descent is
involved; the quantifier is narrowed, not discharged.

With that reduction, (2) ⇒ (1) needs no descent either. A test morphism
`p : yoneda.obj W ⟶ X ×_Y X` has two components `p₁, p₂ : yoneda.obj W ⟶ X` with
`p₁ ≫ f = p₂ ≫ f =: g`, so it factors as a pair of sections of the base change
`X ×_Y (yoneda.obj W) ⟶ yoneda.obj W` followed by the canonical comparison
`q : (X ×_Y W) ×_W (X ×_Y W) ⟶ X ×_Y X`. Since `yoneda.obj W` is itself a quasi-compact
algebraic space when its total scheme is compact, clause (2) at `(W, g)` applies directly to
that pair of sections, and `CategoryTheory.Limits.isPullback_diagonal_pullback_snd` identifies
the two fibre products. Clause (2) is used only at the representable test objects, and its
conclusion is used only at representable test objects: the ∀-form appears on both sides of the
implication, which is why no descent lemma is required.

What is *not* available this way is any implication into (1) from a hypothesis that is only
assumed on a subfamily of test objects: (3) ⇒ (1) would need the test object `W` above to be
reduced to an affine one, (5) ⇒ (1) would need it to be reduced along the given étale atlas,
and (6) ⇒ (1) along the given Zariski covering. Each of those is a genuine descent statement
for `AlgebraicGeometry.Space.IsQuasiCompactSpace`, not a change of quantifier. The comparison
(3) ⇔ (4) with the absolute quasi-separatedness of Stacks 03BS is independent of all of this and
runs through `CategoryTheory.OverShriek.relocalizePresheafFunctor`.

The two étale helpers come from
`AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC`, which is imported here:
`AlgebraicGeometry.Space.isEtale_of_presheaf_etale` and
`AlgebraicGeometry.Space.presheaf_etale_of_isEtale`, both stating the morphism implicitly.
`AlgebraicGeometry.Space.presheaf_id_of_isIso` duplicates
`AlgebraicGeometry.presheaf_id_of_iso` of
`AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category`.

## References

* [Stacks Project, Tag 03KM](https://stacks.math.columbia.edu/tag/03KM)
* [Stacks Project, Tag 03HE](https://stacks.math.columbia.edu/tag/03HE)
* [Stacks Project, Tag 03HL](https://stacks.math.columbia.edu/tag/03HL)
* [Stacks Project, Tag 03E3](https://stacks.math.columbia.edu/tag/03E3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Relative properties of isomorphisms and of étale charts -/

variable {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The identity of a representable presheaf on the big fppf site of `S` has every relative
property whose tested property of morphisms of the site holds for the isomorphisms: every
represented base change of an identity is an isomorphism. -/
theorem presheaf_id_of_isIso (P : MorphismProperty (BigFppfOver B S hS))
    (hP : ∀ ⦃V W : BigFppfOver B S hS⦄ (h : V ⟶ W), IsIso h → P h) (U : BigFppfOver B S hS) :
    P.presheaf (𝟙 (yoneda.obj U)) := by
  refine ⟨Functor.relativelyRepresentable.of_isIso yoneda _, ?_⟩
  intro A C g fst snd hpb
  have : IsIso (yoneda.map snd) := hpb.isIso_snd_of_isIso
  have : IsIso snd := Functor.FullyFaithful.isIso_of_isIso_map Yoneda.fullyFaithful snd
  exact hP snd ‹IsIso snd›

/-- Every represented base change of the identity of a representable presheaf is surjective. -/
theorem presheaf_surjective_id (U : BigFppfOver B S hS) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) (𝟙 (yoneda.obj U)) := by
  refine presheaf_id_of_isIso B S hS _ ?_ U
  intro V W h hh
  have := hh
  change Surjective ((BigFppfOver.toScheme B S hS).map h)
  infer_instance

/-! ### Quasi-compactness of a representable presheaf and of a quotient -/

/-- A representable presheaf on the big fppf site of `S` whose total scheme is compact is a
quasi-compact algebraic space: its own identity is a surjective étale chart. -/
theorem isQuasiCompactSpace_yoneda (U : BigFppfOver B S hS)
    (hU : CompactSpace ((BigFppfOver.toScheme B S hS).obj U)) :
    IsQuasiCompactSpace B S hS (yoneda.obj U) :=
  ⟨U, 𝟙 (yoneda.obj U), hU, presheaf_surjective_id B S hS U,
    fun _ _ hφ ↦ by simpa using hφ⟩

/-- Quasi-compactness of an algebraic space over `S` passes along a surjective étale morphism:
a compact surjective étale chart of the source, composed with the morphism, is one of the
target. -/
theorem isQuasiCompactSpace_of_surjective_etale (f : F ⟶ G)
    (hsurj : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f)
    (hetale : IsEtale B S hS f) (hF : IsQuasiCompactSpace B S hS F) :
    IsQuasiCompactSpace B S hS G := by
  obtain ⟨U, c, hU, hcsurj, hcetale⟩ := hF
  refine ⟨U, c ≫ f, hU, ?_, isEtale_comp B S hS hcetale hetale⟩
  let P := MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)
  let _ : MorphismProperty.IsStableUnderComposition
      (@Surjective.{u} : MorphismProperty Scheme.{u}) :=
    ⟨fun _ _ hf hg ↦ ⟨hg.1.comp hf.1⟩⟩
  let _ : P.IsStableUnderComposition :=
    MorphismProperty.IsStableUnderComposition.inverseImage
      (F := BigFppfOver.toScheme B S hS)
  let _ : P.presheaf.IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition P
  exact MorphismProperty.comp_mem P.presheaf c f hcsurj hsurj

/-! ### Reduction of quasi-compactness to compact representable test objects -/

/-- **Stacks 03HE, reduced to representable test objects.** A morphism of presheaves on the big
fppf site of `S` is quasi-compact as soon as its base change along every morphism from a
representable presheaf with compact total scheme has quasi-compact source. The quantifier over
all quasi-compact algebraic spaces is narrowed by replacing a test object by one of its compact
surjective étale charts. -/
theorem isQuasiCompact_of_forall_isQuasiCompactSpace_pullback (f : F ⟶ G)
    (h : ∀ (U : BigFppfOver B S hS),
      CompactSpace ((BigFppfOver.toScheme B S hS).obj U) →
      ∀ (p : yoneda.obj U ⟶ G), IsQuasiCompactSpace B S hS (pullback p f)) :
    IsQuasiCompact B S hS f := by
  intro Z _ hZ k
  obtain ⟨U, c, hU, hcsurj, hcetale⟩ := hZ
  have hw : (pullback.fst (c ≫ k) f ≫ c) ≫ k = pullback.snd (c ≫ k) f ≫ f := by
    rw [Category.assoc]
    exact pullback.condition
  set m := pullback.lift (pullback.fst (c ≫ k) f ≫ c) (pullback.snd (c ≫ k) f) hw with hm
  have hmfst : m ≫ pullback.fst k f = pullback.fst (c ≫ k) f ≫ c := pullback.lift_fst _ _ _
  have hmsnd : m ≫ pullback.snd k f = pullback.snd (c ≫ k) f := pullback.lift_snd _ _ _
  have hsq : IsPullback m (pullback.fst (c ≫ k) f) (pullback.fst k f) c := by
    refine IsPullback.of_right ?_ hmfst (IsPullback.of_hasPullback k f).flip
    rw [hmsnd]
    exact (IsPullback.of_hasPullback (c ≫ k) f).flip
  have hmsurj := (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
    (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))).of_isPullback hsq.flip hcsurj
  have hmetale := (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
    (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))).of_isPullback hsq.flip
      (presheaf_etale_of_isEtale B S hS hcetale)
  exact isQuasiCompactSpace_of_surjective_etale B S hS m hmsurj
    (isEtale_of_presheaf_etale B S hS hmetale) (h U hU (c ≫ k))

/-- **The bridge from the relative morphism property to Stacks 03HE.** A morphism of presheaves
on the big fppf site of `S` all of whose represented base changes are quasi-compact morphisms of
schemes is a quasi-compact morphism of algebraic spaces: its base change along a morphism from a
representable presheaf with compact total scheme is representable with compact total scheme. -/
theorem isQuasiCompact_of_presheaf (f : F ⟶ G)
    (hf : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@QuasiCompact.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f) :
    IsQuasiCompact B S hS f := by
  refine isQuasiCompact_of_forall_isQuasiCompactSpace_pullback B S hS f (fun U hU p ↦ ?_)
  have _ : CompactSpace ((BigFppfOver.toScheme B S hS).obj U) := hU
  have _ : QuasiCompact ((BigFppfOver.toScheme B S hS).map (hf.rep.snd p)) :=
    hf.property_snd p
  have hcompact : CompactSpace
      ((BigFppfOver.toScheme B S hS).obj (hf.rep.pullback p)) :=
    QuasiCompact.compactSpace_of_compactSpace
      ((BigFppfOver.toScheme B S hS).map (hf.rep.snd p))
  exact isQuasiCompactSpace_of_iso B S hS (hf.rep.isPullback p).flip.isoPullback
    (isQuasiCompactSpace_yoneda B S hS _ hcompact)

end AlgebraicGeometry.Space

end
