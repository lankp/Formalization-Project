/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/GluedEtaleQuotientKernelPair.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, documentation, imports and
proofs revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.ElementaryDistinguishedSquare
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.GluedEtaleQuotient
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Etale

/-!
# The kernel pair of the étale map of an elementary distinguished square, as a glued relation

Let `f : V ⟶ X` be the étale morphism of an elementary distinguished square of algebraic spaces with
open subspace `U`, and let `W ⟶ V` be an open immersion with image the part of `V` over `U`. The
kernel pair `V ×_X V` is the diagonal of `V` glued to `W ×_U W` along `W`.

## Main results

* `AlgebraicGeometry.Space.GluedEtaleQuotient.isPullback_of_isElementaryDistinguishedSquare`: the
  glued relation is the kernel pair `V ×_X V` of the étale morphism of an elementary distinguished
  square.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

/-! ### The kernel pair of the étale map, as a glued relation -/

namespace AlgebraicGeometry.Space.GluedEtaleQuotient

/-- Let `D` be a subfunctor of `X` over which `f : V ⟶ X` is an isomorphism. Then the part of
`V ×_X V` over `D` lies on the relative diagonal of `f`. -/
theorem snd_eq_comp_diagonal_of_isIso_fromPreimage {C : Type*} [Category* C] {X V : C ⥤ Type u}
    (D : Subfunctor X) (f : V ⟶ X) [IsIso (D.fromPreimage f)] :
    pullback.snd D.ι (pullback.fst f f ≫ f) =
      (pullback.snd D.ι (pullback.fst f f ≫ f) ≫ pullback.fst f f) ≫ pullback.diagonal f := by
  have hE : IsPullback (D.fromPreimage f) (D.preimage f).ι D.ι f :=
    Subfunctor.isPullback_preimage f D
  have h₁ : pullback.fst D.ι (pullback.fst f f ≫ f) ≫ D.ι =
      (pullback.snd D.ι (pullback.fst f f ≫ f) ≫ pullback.fst f f) ≫ f :=
    pullback.condition.trans (Category.assoc _ _ _).symm
  have h₂ : pullback.fst D.ι (pullback.fst f f ≫ f) ≫ D.ι =
      (pullback.snd D.ι (pullback.fst f f ≫ f) ≫ pullback.snd f f) ≫ f :=
    pullback.condition.trans ((congrArg (pullback.snd D.ι (pullback.fst f f ≫ f) ≫ ·)
      pullback.condition).trans (Category.assoc _ _ _).symm)
  have hl : hE.lift _ _ h₁ = hE.lift _ _ h₂ := by
    rw [← cancel_mono (D.fromPreimage f), hE.lift_fst, hE.lift_fst]
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
  · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, ← hE.lift_snd _ _ h₁, hl,
      hE.lift_snd]

/-- Every point of `V ×_X V` lies either on the relative diagonal of `f` or on the part of `V ×_X V`
lying over the open subspace `U`. -/
theorem kernelPair_points_mem_range_diagonal_or_open
    (B : BigFppfSite.{u})
    {X V : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal X) (U : Subfunctor X) (f : V ⟶ X)
    (h : IsElementaryDistinguishedSquare B (⊤_ Scheme.{u}) B.contains_terminal hX U f)
    (x : points B (⊤_ Scheme.{u}) B.contains_terminal (pullback f f)) :
    x ∈ Set.range (pointsMap B (⊤_ Scheme.{u}) B.contains_terminal V (pullback.diagonal f)) ∨
      x ∈ Set.range (pointsMap B (⊤_ Scheme.{u}) B.contains_terminal
        (pullback U.ι (pullback.fst f f ≫ f))
        (pullback.snd U.ι (pullback.fst f f ≫ f))) := by
  set q : pullback f f ⟶ X := pullback.fst f f ≫ f with hq
  by_cases hy : pointsMap B (⊤_ Scheme.{u}) B.contains_terminal (pullback f f) q x ∈
      Set.range (pointsMap B (⊤_ Scheme.{u}) B.contains_terminal U.toFunctor U.ι)
  · obtain ⟨z, hz⟩ := hy
    obtain ⟨t, -, ht⟩ :=
      exists_points_of_isPullback B (⊤_ Scheme.{u}) B.contains_terminal
        (IsPullback.of_hasPullback U.ι q) z x hz
    exact Or.inr ⟨t, ht⟩
  · obtain ⟨D, hD, hrange⟩ :
        ∃ (D : Subfunctor X), IsIso (D.fromPreimage f) ∧
          Set.range (pointsMap B (⊤_ Scheme.{u}) B.contains_terminal D.toFunctor D.ι) =
            (Set.range (pointsMap B (⊤_ Scheme.{u}) B.contains_terminal U.toFunctor U.ι))ᶜ :=
      ⟨_, h.isIsoOverComplement,
        range_pointsMap_ι_reducedClosedSubspace B
          (⊤_ Scheme.{u}) B.contains_terminal X hX _ h.isClosedComplement⟩
    obtain ⟨d, hd⟩ : pointsMap B (⊤_ Scheme.{u}) B.contains_terminal (pullback f f) q x ∈
        Set.range (pointsMap B (⊤_ Scheme.{u}) B.contains_terminal D.toFunctor D.ι) := hrange ▸ hy
    obtain ⟨t, -, ht⟩ :=
      exists_points_of_isPullback B (⊤_ Scheme.{u}) B.contains_terminal
        (IsPullback.of_hasPullback D.ι q) d x hd
    refine Or.inl ⟨pointsMap B (⊤_ Scheme.{u}) B.contains_terminal (pullback D.ι q)
      (pullback.snd D.ι q ≫ pullback.fst f f) t, ?_⟩
    rwa [← pointsMap_comp_apply, ← snd_eq_comp_diagonal_of_isIso_fromPreimage]

/-- The relative diagonal of `f` and the part of `V ×_X V` lying over the open subspace form an
étale covering of `V ×_X V`. -/
theorem isEtaleCovering_kernelPair
    (B : BigFppfSite.{u})
    {X V : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal X) (U : Subfunctor X) (f : V ⟶ X)
    (h : IsElementaryDistinguishedSquare B (⊤_ Scheme.{u}) B.contains_terminal hX U f) :
    IsEtaleCovering B (⊤_ Scheme.{u}) B.contains_terminal
      (fun | false => V | true => pullback U.ι (pullback.fst f f ≫ f))
      (fun | false => pullback.diagonal f
           | true => pullback.snd U.ι (pullback.fst f f ≫ f)) := by
  let W' : AlgebraicSpaces B (⊤_ Scheme.{u}) B.contains_terminal := ⟨X, hX⟩
  let V' : AlgebraicSpaces B (⊤_ Scheme.{u}) B.contains_terminal := ⟨V, h.isAlgebraicSpace⟩
  let U' : AlgebraicSpaces B (⊤_ Scheme.{u}) B.contains_terminal :=
    ⟨U.toFunctor, h.isOpenSubspace.1⟩
  let v' : V' ⟶ W' := ObjectProperty.homMk f
  let i' : U' ⟶ W' := ObjectProperty.homMk U.ι
  let R' : AlgebraicSpaces B (⊤_ Scheme.{u}) B.contains_terminal :=
    AlgebraicSpaces.fiberProduct B (⊤_ Scheme.{u}) B.contains_terminal v' v'
  let r₁ : R' ⟶ V' := ObjectProperty.homMk (pullback.fst f f)
  let T' : AlgebraicSpaces B (⊤_ Scheme.{u}) B.contains_terminal :=
    AlgebraicSpaces.fiberProduct B (⊤_ Scheme.{u}) B.contains_terminal i' (r₁ ≫ v')
  have hsq := AlgebraicSpaces.isPullback_fiberProduct B (⊤_ Scheme.{u}) B.contains_terminal i'
    (r₁ ≫ v')
  refine ⟨isAlgebraicSpace_pullback B (⊤_ Scheme.{u}) B.contains_terminal f f h.isAlgebraicSpace
      h.isAlgebraicSpace hX,
    ?_, ?_, ?_⟩
  · rintro (_ | _)
    · exact h.isAlgebraicSpace
    · exact T'.property
  · rintro (_ | _)
    · exact isEtale_of_presheaf_etale B (⊤_ Scheme.{u}) B.contains_terminal
        (presheaf_etale_of_isOpenImmersion B (⊤_ Scheme.{u}) B.contains_terminal
        (isOpenImmersion_diagonal_of_isUnramified B (⊤_ Scheme.{u}) B.contains_terminal
          h.isAlgebraicSpace hX f
          (isUnramified_of_isEtale B (⊤_ Scheme.{u}) B.contains_terminal h.isEtale)))
    · exact isEtale_of_presheaf_etale B (⊤_ Scheme.{u}) B.contains_terminal
        (presheaf_etale_of_isOpenImmersion B (⊤_ Scheme.{u}) B.contains_terminal
        (isOpenImmersion_of_isPullback B (⊤_ Scheme.{u}) B.contains_terminal hsq
          h.isOpenSubspace.2))
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain hx | hx := kernelPair_points_mem_range_diagonal_or_open B hX U f h x
    · exact Set.mem_iUnion.mpr ⟨false, hx⟩
    · exact Set.mem_iUnion.mpr ⟨true, hx⟩

variable {B : BigFppfSite.{u}}
  {X : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
  (hX : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal X)
  {U : Subfunctor X} {W V : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal}
  (f : yoneda.obj V ⟶ X)
  (h : IsElementaryDistinguishedSquare B (⊤_ Scheme.{u}) B.contains_terminal hX U f)
  (w : yoneda.obj W ⟶ U.toFunctor)
  (hw : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)).presheaf w)
  (ι : W ⟶ V) [AlgebraicGeometry.IsOpenImmersion
    ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map ι)]
  (hWV : IsPullback w (yoneda.map ι) U.ι f)

include hWV hX in
/-- The two maps of the glued relation have the same composite with `f`. -/
theorem tgt_f : yoneda.map (tgt w hw ι) ≫ f = yoneda.map (src w hw ι) ≫ f := by
  refine relation_yoneda_hom_ext w hw ι hX.isSheaf ?_ ?_
  · rw [← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, inlV_tgt, inlV_src]
  · rw [← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, inrQ_tgt, inrQ_src, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc, ← hWV.w,
      ← Category.assoc, ← Category.assoc, (isPullback_kernel w hw).w]

/-! ### The kernel pair -/

section KernelPair

variable {hX f}

/-- The piece of `V ×_X V` lying over `U`. -/
local notation "PU" => pullback U.ι (pullback.fst f f ≫ f)

/-- The first point of `V ×_X V` over `U`, lifted to `W`. -/
noncomputable abbrev liftFst : PU ⟶ yoneda.obj W :=
  hWV.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst f f)
    (pullback.condition.trans (Category.assoc _ _ _).symm)

/-- The second point of `V ×_X V` over `U`, lifted to `W`. -/
noncomputable abbrev liftSnd : PU ⟶ yoneda.obj W :=
  hWV.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.snd f f)
    ((pullback.condition.trans (congrArg (pullback.snd U.ι (pullback.fst f f ≫ f) ≫ ·)
      pullback.condition)).trans (Category.assoc _ _ _).symm)

/-- The part of `V ×_X V` over `U` maps to `Q = W ×_U W`. -/
noncomputable abbrev liftQ : PU ⟶ yoneda.obj (kernelObj w hw) :=
  (isPullback_kernel w hw).lift (liftSnd w ι hWV) (liftFst w ι hWV)
    (by rw [hWV.lift_fst, hWV.lift_fst])

/-- Composing the map from the part of `V ×_X V` over `U` to the glued relation with the first map
of the relation gives the first projection of `V ×_X V`. -/
theorem liftQ_tgt : (liftQ w hw ι hWV ≫ yoneda.map (inrQ w hw ι)) ≫ yoneda.map (tgt w hw ι) =
    pullback.snd _ _ ≫ pullback.fst f f := by
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp, inrQ_tgt,
    CategoryTheory.Functor.map_comp, ← Category.assoc, (isPullback_kernel w hw).lift_snd,
    hWV.lift_snd]

/-- Composing the map from the part of `V ×_X V` over `U` to the glued relation with the second map
of the relation gives the second projection of `V ×_X V`. -/
theorem liftQ_src : (liftQ w hw ι hWV ≫ yoneda.map (inrQ w hw ι)) ≫ yoneda.map (src w hw ι) =
    pullback.snd _ _ ≫ pullback.snd f f := by
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp, inrQ_src,
    CategoryTheory.Functor.map_comp, ← Category.assoc, (isPullback_kernel w hw).lift_fst,
    hWV.lift_snd]

end KernelPair

include h hWV in
/-- The fibre product `V ×_X V` maps to the glued relation compatibly with the projections to
`V`. -/
theorem exists_comp_tgt_eq_and_comp_src_eq :
    ∃ ψ : pullback f f ⟶ yoneda.obj (relationObj w hw ι),
      ψ ≫ yoneda.map (tgt w hw ι) = pullback.fst f f ∧
        ψ ≫ yoneda.map (src w hw ι) = pullback.snd f f := by
  have hcov := isFppfCovering_of_isEtaleCovering B (⊤_ Scheme.{u}) B.contains_terminal
    (isEtaleCovering_kernelPair B hX U f h)
  let Xc : Bool → (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u :=
    fun | false => yoneda.obj V | true => pullback U.ι (pullback.fst f f ≫ f)
  let cov : ∀ b, Xc b ⟶ pullback f f :=
    fun | false => pullback.diagonal f | true => pullback.snd U.ι (pullback.fst f f ≫ f)
  let g : ∀ b : Bool, Xc b ⟶ yoneda.obj (relationObj w hw ι) :=
    fun | false => yoneda.map (inlV w hw ι) | true => liftQ w hw ι hWV ≫ yoneda.map (inrQ w hw ι)
  have hg₁ : ∀ b, g b ≫ yoneda.map (tgt w hw ι) = cov b ≫ pullback.fst f f := by
    rintro (_ | _)
    · exact (yoneda.map_comp _ _).symm.trans ((congrArg yoneda.map (inlV_tgt w hw ι)).trans
        ((yoneda.map_id V).trans (pullback.diagonal_fst f).symm))
    · exact liftQ_tgt w hw ι hWV
  have hg₂ : ∀ b, g b ≫ yoneda.map (src w hw ι) = cov b ≫ pullback.snd f f := by
    rintro (_ | _)
    · exact (yoneda.map_comp _ _).symm.trans ((congrArg yoneda.map (inlV_src w hw ι)).trans
        ((yoneda.map_id V).trans (pullback.diagonal_snd f).symm))
    · exact liftQ_src w hw ι hWV
  obtain ⟨ψ, hψ, -⟩ := existsUnique_desc_of_isFppfCovering B
    (⊤_ Scheme.{u}) B.contains_terminal Xc cov hcov
    (isAlgebraicSpace_yoneda B (⊤_ Scheme.{u}) B.contains_terminal (relationObj w hw ι)).isSheaf g
      fun i j ↦
      relation_yoneda_jointlyMono w hw ι _ _
        (by rw [Category.assoc, Category.assoc, hg₂, hg₂, pullback.condition_assoc])
        (by rw [Category.assoc, Category.assoc, hg₁, hg₁, pullback.condition_assoc])
  have hV := h.isAlgebraicSpace.isSheaf
  exact ⟨ψ, hom_ext_of_isFppfCovering B (⊤_ Scheme.{u}) B.contains_terminal Xc cov hcov hV
    fun b ↦ by
      rw [reassoc_of% (hψ b), hg₁],
    hom_ext_of_isFppfCovering B (⊤_ Scheme.{u}) B.contains_terminal Xc cov hcov hV fun b ↦ by
      rw [reassoc_of% (hψ b), hg₂]⟩

include h hWV in
/-- The glued relation is the kernel pair `V ×_X V` of the étale morphism of an elementary
distinguished square. -/
theorem isPullback_of_isElementaryDistinguishedSquare :
    IsPullback (yoneda.map (tgt w hw ι)) (yoneda.map (src w hw ι)) f f := by
  obtain ⟨ψ, hψ₁, hψ₂⟩ := exists_comp_tgt_eq_and_comp_src_eq hX f h w hw ι hWV
  let c : yoneda.obj (relationObj w hw ι) ⟶ pullback f f :=
    pullback.lift (yoneda.map (tgt w hw ι)) (yoneda.map (src w hw ι)) (tgt_f hX f w hw ι hWV)
  have hc₁ : c ≫ pullback.fst f f = yoneda.map (tgt w hw ι) := pullback.lift_fst _ _ _
  have hc₂ : c ≫ pullback.snd f f = yoneda.map (src w hw ι) := pullback.lift_snd _ _ _
  refine IsPullback.of_iso_pullback ⟨tgt_f hX f w hw ι hWV⟩ ⟨c, ψ, ?_, ?_⟩ hc₁ hc₂
  · refine relation_yoneda_jointlyMono w hw ι _ _ ?_ ?_
    · rw [Category.assoc, hψ₂, hc₂, Category.id_comp]
    · rw [Category.assoc, hψ₁, hc₁, Category.id_comp]
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hc₁, hψ₁, Category.id_comp]
    · rw [Category.assoc, hc₂, hψ₂, Category.id_comp]

end AlgebraicGeometry.Space.GluedEtaleQuotient

end
