/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiSeparatedTfae03KM.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms

/-!
# Quasi-compact morphisms and base changes along schemes

A morphism of algebraic spaces is quasi-compact if its base changes along quasi-compact schemes are
quasi-compact, in particular if it is representable and its base changes along schemes are
quasi-compact morphisms.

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

/-! ### Identities -/

variable {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `P` be a property of morphisms that isomorphisms have. The base changes of the identity of a
scheme have `P`. -/
theorem presheaf_id_of_isIso (P : MorphismProperty (BigFppfOver B S hS))
    (hP : ∀ ⦃V W : BigFppfOver B S hS⦄ (h : V ⟶ W), IsIso h → P h) (U : BigFppfOver B S hS) :
    P.presheaf (𝟙 (yoneda.obj U)) := by
  refine ⟨Functor.relativelyRepresentable.of_isIso yoneda _, ?_⟩
  intro A C g fst snd hpb
  have : IsIso (yoneda.map snd) := hpb.isIso_snd_of_isIso
  have : IsIso snd := Functor.FullyFaithful.isIso_of_isIso_map Yoneda.fullyFaithful snd
  exact hP snd ‹IsIso snd›

/-- The base changes of the identity of a scheme are surjective. -/
theorem presheaf_surjective_id (U : BigFppfOver B S hS) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) (𝟙 (yoneda.obj U)) := by
  refine presheaf_id_of_isIso B S hS _ ?_ U
  intro V W h hh
  have := hh
  change Surjective ((BigFppfOver.toScheme B S hS).map h)
  infer_instance

/-! ### Quasi-compact algebraic spaces -/

/-- Let `F ⟶ G` be a surjective étale morphism. If `F` is quasi-compact, then so is `G`. -/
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

/-! ### Quasi-compact morphisms -/

/-- A morphism is quasi-compact if its base change along every quasi-compact scheme is a
quasi-compact algebraic space. -/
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

/-- A representable morphism is quasi-compact if its base changes along schemes are quasi-compact.
-/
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
    (isQuasiCompact_yoneda_of_compact B S hS _ hcompact)

end AlgebraicGeometry.Space

end
