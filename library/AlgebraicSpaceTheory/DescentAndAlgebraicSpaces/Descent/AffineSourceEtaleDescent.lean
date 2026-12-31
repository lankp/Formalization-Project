/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AffineSourceEtaleDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.AffineBaseEtaleDescent

/-!
# Effective descent along surjective étale morphisms of affine schemes

## Main results

* `AlgebraicGeometry.BigFppfOver.exists_affine_surjective_etale_refinement`: a surjective étale
  morphism to an affine scheme is refined by one with affine source.
* `AlgebraicGeometry.Space.isEffectiveDescentAlongSurjectiveEtale_of_affineBase_affineSource`:
  effective descent along the surjective étale morphisms of the big fppf site follows from the case
  of affine source and target.
-/

@[expose] public section

open Cardinal CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An affine scheme is covered by the images of finitely many affine opens under a surjective étale
morphism. -/
private theorem exists_finset_affineOpens_univ_subset {X Y : Scheme.{u}} [IsAffine Y] (f : X ⟶ Y)
    [Surjective f] [Etale f] :
    ∃ t : Finset X.affineOpens, (Set.univ : Set Y) ⊆ ⋃ U ∈ t, f.base '' (U.1 : Set X) := by
  refine (CompactSpace.isCompact_univ (X := Y)).elim_finite_subcover _
    (fun U : X.affineOpens ↦ f.isOpenMap _ U.1.2) fun x _ ↦ ?_
  obtain ⟨y, hy⟩ := Surjective.surj (f := f) x
  obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.1
    ((iSup_affineOpens_eq_top X).ge (show y ∈ (⊤ : X.Opens) from trivial))
  exact Set.mem_iUnion.2 ⟨U, y, hU, hy⟩

/-- Let `q : c ⟶ a` be a surjective étale morphism of the big fppf site of `S` with `a` affine.
There is a morphism `p : c' ⟶ c` with `c'` affine such that `p ≫ q` is surjective, étale and
quasi-compact. -/
theorem BigFppfOver.exists_affine_surjective_etale_refinement
    {a c : BigFppfOver B S hS} (ha : IsAffine ((BigFppfOver.toScheme B S hS).obj a))
    (q : c ⟶ a) (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqe : Etale ((BigFppfOver.toScheme B S hS).map q)) :
    ∃ (c' : BigFppfOver B S hS) (p : c' ⟶ c),
      IsAffine ((BigFppfOver.toScheme B S hS).obj c') ∧
        Surjective ((BigFppfOver.toScheme B S hS).map (p ≫ q)) ∧
          Etale ((BigFppfOver.toScheme B S hS).map (p ≫ q)) ∧
            QuasiCompact ((BigFppfOver.toScheme B S hS).map (p ≫ q)) := by
  obtain ⟨t, ht⟩ := exists_finset_affineOpens_univ_subset ((BigFppfOver.toScheme B S hS).map q)
  choose V u hu hurange hVaff using fun U ↦ BigFppfOver.exists_affineOpen_restrict B S hS c U
  have (U : {U // U ∈ t}) : IsAffine ((BigFppfOver.toScheme B S hS).obj (V U.1)) := hVaff U.1
  have : MorphismProperty.RespectsIso (@Surjective.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.RespectsIso (@Etale.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  obtain ⟨c', inj, e, he, hdesc⟩ := BigFppfOver.exists_coproduct_of_mk_le_aleph0
    (σ := {U // U ∈ t}) Cardinal.mk_le_aleph0 (fun U ↦ V U.1)
  obtain ⟨p, hp⟩ := hdesc (fun U ↦ u U.1)
  have key : e.hom ≫ (BigFppfOver.toScheme B S hS).map (p ≫ q) =
      Sigma.desc fun U : {U // U ∈ t} ↦
        (BigFppfOver.toScheme B S hS).map (u U.1) ≫ (BigFppfOver.toScheme B S hS).map q := by
    refine Sigma.hom_ext _ _ fun U ↦ ?_
    rw [← Category.assoc, he U, Sigma.ι_comp_desc, Functor.map_comp, ← Category.assoc,
      ← Functor.map_comp, hp U]
  have hc' : IsAffine ((BigFppfOver.toScheme B S hS).obj c') := IsAffine.of_isIso e.inv
  refine ⟨c', p, hc', (MorphismProperty.cancel_left_of_respectsIso @Surjective.{u} e.hom _).1 ?_,
    (MorphismProperty.cancel_left_of_respectsIso @Etale.{u} e.hom _).1 ?_, inferInstance⟩
  · rw [key]
    refine Surjective.sigmaDesc_of_union_range_eq_univ (Set.eq_univ_of_univ_subset
      (ht.trans (Set.iUnion₂_subset fun U hU ↦ Set.subset_iUnion_of_subset ⟨U, hU⟩ ?_)))
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := (hurange U).ge hy
    exact ⟨z, Scheme.Hom.comp_apply _ _ z⟩
  · rw [key]
    have : IsZariskiLocalAtSource (@Etale.{u}) :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
    exact IsZariskiLocalAtSource.sigmaDesc fun U ↦ have := hu U.1; inferInstance

namespace Space

/-- Let `P` be a property of morphisms of schemes that respects isomorphisms and descends along
surjective flat morphisms locally of finite presentation. If `P` descends effectively along the
quasi-compact surjective étale morphisms of affine objects of the big fppf site of `S`, then it
does so along all its surjective étale morphisms. This is the first step of [Stacks, Tag 02W8]. -/
theorem isEffectiveDescentAlongSurjectiveEtale_of_affineBase_affineSource
    {P : MorphismProperty Scheme.{u}}
    [P.RespectsIso] [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (H : ∀ ⦃X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y),
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) X →
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y →
      ∀ ⦃a c : BigFppfOver B S hS⦄ (h : yoneda.obj a ⟶ Y) (q : c ⟶ a),
        IsAffine ((BigFppfOver.toScheme B S hS).obj a) →
        IsAffine ((BigFppfOver.toScheme B S hS).obj c) →
        Surjective ((BigFppfOver.toScheme B S hS).map q) →
        Etale ((BigFppfOver.toScheme B S hS).map q) →
        QuasiCompact ((BigFppfOver.toScheme B S hS).map q) →
        ∀ ⦃A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u⦄ (m : A ⟶ X) (r : A ⟶ yoneda.obj c),
          IsPullback m r f (yoneda.map q ≫ h) →
          (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf r →
          (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f h)) :
    IsEffectiveDescentAlongSurjectiveEtale B S hS P := by
  refine isEffectiveDescentAlongSurjectiveEtale_of_affineBase ?_
  intro X Y f hX hY a c h q ha hqs hqe A m r sq hr
  have hstable := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
    (P.inverseImage (BigFppfOver.toScheme B S hS))
  obtain ⟨c', p, hc'aff, hps, hpe, hpqc⟩ :=
    BigFppfOver.exists_affine_surjective_etale_refinement ha q hqs hqe
  have hbc : IsPullback (pullback.fst r (yoneda.map p)) (pullback.snd r (yoneda.map p)) r
      (yoneda.map p) := IsPullback.of_hasPullback _ _
  have hsq : IsPullback (pullback.fst r (yoneda.map p) ≫ m) (pullback.snd r (yoneda.map p)) f
      (yoneda.map (p ≫ q) ≫ h) := by
    simpa [Functor.map_comp] using hbc.paste_horiz sq
  exact H f hX hY h (p ≫ q) ha hc'aff hps hpe hpqc _ _ hsq
    (MorphismProperty.of_isPullback hbc hr)

end Space

end AlgebraicGeometry

end
