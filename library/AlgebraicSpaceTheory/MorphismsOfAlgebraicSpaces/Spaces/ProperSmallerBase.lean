/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProperSmallerBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Extension
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Groupoids.GroupActionRelation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSmallerBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.ModulesOnSites.IdealSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeComposite
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.IdealEquality
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import SchemeTheory.Divisors.SequenceSpreadingOut
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.Schemes.IdealSheafAffine
public import SchemeTheory.Schemes.ModuleSpecGammaAdditive

/-!
# Properness and change of the base scheme

Let `W ⟶ S` be a morphism of schemes. A presheaf `F` over `W` has an extension to `S`, whose
sections over `T ⟶ S` are the pairs of a morphism `T ⟶ W` over `S` and a section of `F`. For an
algebraic space it is the same space regarded over `S`. A morphism of algebraic spaces over `W` is
quasi-compact, quasi-separated, of finite type, universally closed or proper if and only if its
extension to `S` is.

## References

* [Stacks Project, Tag 03HE](https://stacks.math.columbia.edu/tag/03HE)
* [Stacks Project, Tag 03HI](https://stacks.math.columbia.edu/tag/03HI)
* [Stacks Project, Tag 03HL](https://stacks.math.columbia.edu/tag/03HL)
* [Stacks Project, Tag 03I4](https://stacks.math.columbia.edu/tag/03I4)
* [Stacks Project, Tag 03I5](https://stacks.math.columbia.edu/tag/03I5)
* [Stacks Project, Tag 03ZM](https://stacks.math.columbia.edu/tag/03ZM)
* [Stacks Project, Tag 04SG](https://stacks.math.columbia.edu/tag/04SG)
* [Stacks Project, Tag 04XB](https://stacks.math.columbia.edu/tag/04XB)
-/

@[expose] public section

open CategoryTheory Opposite CategoryTheory.Limits

universe u

local instance (priority := high) hasLimitsOfShape_discrete_presheaf_properSmallerBase
    {B : AlgebraicGeometry.BigFppfSite.{u}} {S : AlgebraicGeometry.Scheme.{u}}
    {hS : B.Contains S} {J : Type} :
    HasLimitsOfShape (Discrete J) ((AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  Limits.functorCategoryHasLimitsOfShape

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (W S : Scheme.{u}) (hW : B.Contains W) (hS : B.Contains S)
  (h : B.obj hW ⟶ B.obj hS)

/-! ### Representable properties of a morphism -/

/-- A square over `W` with representable sides is cartesian if its extension to `S` is cartesian. -/
theorem isPullback_of_isPullback_relocalizeMap
    {X Y : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u} {k : X ⟶ Y}
    {T V : BigFppfOver B W hW} {p : yoneda.obj T ⟶ X} {e : yoneda.obj V ⟶ Y} {r : T ⟶ V}
    (hp : IsPullback (relocalizeChart B W S hW hS h p)
      (yoneda.map ((Over.map h).map r))
      ((OverShriek.relocalizePresheafFunctor h).map k)
      (relocalizeChart B W S hW hS h e)) :
    IsPullback p (yoneda.map r) k e := by
  have _ : ReflectsLimitsOfShape WalkingCospan (OverShriek.relocalizePresheafFunctor h) :=
    reflectsLimitsOfShape_of_reflectsIsomorphisms
  have _ := relocalizePresheaf_faithful h
  have key : IsPullback ((OverShriek.relocalizePresheafFunctor h).map p)
      ((OverShriek.relocalizePresheafFunctor h).map (yoneda.map r))
      ((OverShriek.relocalizePresheafFunctor h).map k)
      ((OverShriek.relocalizePresheafFunctor h).map e) := by
    refine hp.of_iso
      (relocalizedYonedaIso B (B.obj hW) (B.obj hS) h T).symm
      (Iso.refl _)
      (relocalizedYonedaIso B (B.obj hW) (B.obj hS) h V).symm
      (Iso.refl _) ?_ ?_ ?_ ?_
    · simp [relocalizeChart]
    · simp only [Iso.symm_hom]
      rw [Iso.comp_inv_eq, Category.assoc,
        relocalizedYonedaIso_naturality B (B.obj hW) (B.obj hS) h r]
      simp
    · simp
    · simp [relocalizeChart]
  exact IsPullback.of_map (OverShriek.relocalizePresheafFunctor h)
    ((OverShriek.relocalizePresheafFunctor h).map_injective
      (by simpa only [Functor.map_comp] using key.w)) key

/-- Let `X ⟶ Y` be a morphism of presheaves over `W`. A commutative square over `S`, with sides a
morphism `T' ⟶ V₀` of schemes and the extension of `X ⟶ Y`, comes from a scheme over `W`. -/
private theorem exists_relocalizeChart_square {X Y : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u} (k : X ⟶ Y)
    {V₀ : BigFppfOver B W hW} (e₀ : yoneda.obj V₀ ⟶ Y) {T' : BigFppfOver B S hS}
    (p : yoneda.obj T' ⟶ (OverShriek.relocalizePresheafFunctor h).obj X)
    (q : T' ⟶ (Over.map h).obj V₀)
    (w : p ≫ (OverShriek.relocalizePresheafFunctor h).map k =
      yoneda.map q ≫ relocalizeChart B W S hW hS h e₀) :
    ∃ (ψ : T'.left ⟶ B.obj hW) (hψ : ψ ≫ h = T'.hom)
      (p₀ : yoneda.obj (Over.mk ψ : BigFppfOver B W hW) ⟶ X)
      (q₀ : (Over.mk ψ : BigFppfOver B W hW) ⟶ V₀),
      yoneda.map (relocalizeBaseHom B W S hW hS h hψ) ≫ relocalizeChart B W S hW hS h p₀ = p ∧
        relocalizeBaseHom B W S hW hS h hψ ≫ (Over.map h).map q₀ = q ∧ q₀.left = q.left := by
  obtain ⟨ψ, hψ, p₀, hp⟩ := exists_relocalizeChart B W S hW hS h T' p
  have hbase : relocalizeBaseHom B W S hW hS h hψ ≫
      relocalizeOverHom B W S hW hS h (Over.mk ψ) = q ≫ relocalizeOverHom B W S hW hS h V₀ := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_comp,
      ← relocalizeChart_comp_relocalizeToYoneda B W S hW hS h p₀,
      ← relocalizeChart_comp_relocalizeToYoneda B W S hW hS h e₀, ← Category.assoc, ← hp,
      ← relocalizeToYoneda_naturality B W S hW hS h k, ← Category.assoc, w, Category.assoc]
  have hq₀ : q.left ≫ V₀.hom = ψ := by
    have hleft := congrArg Over.Hom.left hbase
    simp only [Over.comp_left, relocalizeOverHom, Over.homMk_left, Over.mk_hom] at hleft
    exact hleft.symm
  refine ⟨ψ, hψ, p₀, Over.homMk q.left hq₀, hp.symm, Over.OverMorphism.ext ?_, rfl⟩
  rw [Over.comp_left, relocalizeBaseHom_left]
  exact Category.id_comp _

/-- Let `Q` be a property of morphisms of schemes that is invariant under isomorphisms. A morphism
of presheaves over `W` is representable with property `Q` if its extension to `S` is. -/
theorem presheaf_relocalizeMap_of (Q : MorphismProperty Scheme.{u})
    [MorphismProperty.RespectsIso Q]
    {X Y : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u} (k : X ⟶ Y)
    (hk : (MorphismProperty.inverseImage Q (BigFppfOver.toScheme B S hS)).presheaf
      ((OverShriek.relocalizePresheafFunctor h).map k)) :
    (MorphismProperty.inverseImage Q (BigFppfOver.toScheme B W hW)).presheaf k := by
  refine MorphismProperty.relative.of_exists (F := yoneda) fun V₀ e₀ ↦ ?_
  have hpull := hk.1.isPullback (relocalizeChart B W S hW hS h e₀)
  obtain ⟨ψ, hψ, p₀, q₀, hp, hq, hl⟩ := exists_relocalizeChart_square B W S hW hS h k e₀ _ _ hpull.w
  refine ⟨Over.mk ψ, p₀, q₀, isPullback_of_isPullback_relocalizeMap B W S hW hS h ?_,
    (congrArg (fun r ↦ Q (B.inclusion.map r)) hl).mpr (hk.2 _ _ _ hpull)⟩
  refine hpull.of_iso (yoneda.mapIso (asIso (relocalizeBaseHom B W S hW hS h hψ))) (Iso.refl _)
    (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · simpa using hp.symm
  · simp [← hq]

end AlgebraicGeometry

/-! ### Diagonals of isomorphic morphisms -/

namespace CategoryTheory.Limits

variable {C : Type*} [Category C] {X Y X' Y' : C}

/-- Let `f : X ⟶ Y` and `f' : X' ⟶ Y'` be isomorphic morphisms. Then `X ×_Y X`, with its projections
composed with `X ≅ X'`, is a fibre product of `f'` with itself. -/
theorem isPullback_pullback_comp_of_arrowIso (f : X ⟶ Y) (f' : X' ⟶ Y') (e₁ : X ⟶ X')
    (e₂ : Y ⟶ Y') [IsIso e₁] [IsIso e₂] (w : e₁ ≫ f' = f ≫ e₂) [HasPullback f f] :
    IsPullback (pullback.fst f f ≫ e₁) (pullback.snd f f ≫ e₁) f' f' :=
  (IsPullback.of_hasPullback f f).of_iso (Iso.refl _) (asIso e₁) (asIso e₁) (asIso e₂)
    (by simp) (by simp) (by simpa using w.symm) (by simpa using w.symm)

/-- The isomorphism `X ×_Y X ≅ X' ×_{Y'} X'` for isomorphic morphisms `X ⟶ Y` and `X' ⟶ Y'`. -/
noncomputable def pullbackSelfIsoOfArrowIso (f : X ⟶ Y) (f' : X' ⟶ Y') (e₁ : X ⟶ X')
    (e₂ : Y ⟶ Y') [IsIso e₁] [IsIso e₂] (w : e₁ ≫ f' = f ≫ e₂)
    [HasPullback f f] [HasPullback f' f'] :
    pullback f f ≅ pullback f' f' :=
  (isPullback_pullback_comp_of_arrowIso f f' e₁ e₂ w).isoPullback

/-- The isomorphism `X ×_Y X ≅ X' ×_{Y'} X'` is compatible with the first projections. -/
@[simp]
theorem pullbackSelfIsoOfArrowIso_hom_fst (f : X ⟶ Y) (f' : X' ⟶ Y') (e₁ : X ⟶ X')
    (e₂ : Y ⟶ Y') [IsIso e₁] [IsIso e₂] (w : e₁ ≫ f' = f ≫ e₂)
    [HasPullback f f] [HasPullback f' f'] :
    (pullbackSelfIsoOfArrowIso f f' e₁ e₂ w).hom ≫ pullback.fst f' f' =
      pullback.fst f f ≫ e₁ :=
  (isPullback_pullback_comp_of_arrowIso f f' e₁ e₂ w).isoPullback_hom_fst

/-- The isomorphism `X ×_Y X ≅ X' ×_{Y'} X'` is compatible with the second projections. -/
@[simp]
theorem pullbackSelfIsoOfArrowIso_hom_snd (f : X ⟶ Y) (f' : X' ⟶ Y') (e₁ : X ⟶ X')
    (e₂ : Y ⟶ Y') [IsIso e₁] [IsIso e₂] (w : e₁ ≫ f' = f ≫ e₂)
    [HasPullback f f] [HasPullback f' f'] :
    (pullbackSelfIsoOfArrowIso f f' e₁ e₂ w).hom ≫ pullback.snd f' f' =
      pullback.snd f f ≫ e₁ :=
  (isPullback_pullback_comp_of_arrowIso f f' e₁ e₂ w).isoPullback_hom_snd

/-- Isomorphic morphisms have isomorphic diagonals. -/
theorem pullback_diagonal_eq_of_arrowIso (f : X ⟶ Y) (f' : X' ⟶ Y') (e₁ : X ⟶ X')
    (e₂ : Y ⟶ Y') [IsIso e₁] [IsIso e₂] (w : e₁ ≫ f' = f ≫ e₂)
    [HasPullback f f] [HasPullback f' f'] :
    pullback.diagonal f' =
      inv e₁ ≫ pullback.diagonal f ≫ (pullbackSelfIsoOfArrowIso f f' e₁ e₂ w).hom := by
  refine pullback.hom_ext ?_ ?_ <;> simp

end CategoryTheory.Limits

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-! ### Isomorphic morphisms -/

section ArrowIso

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y X' Y' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `ι` be an isomorphism. Then `q ≫ ι` is quasi-compact if and only if `q` is. -/
theorem isQuasiCompact_comp_isIso_iff (q : X ⟶ Y) (ι : Y ⟶ Y') [IsIso ι] :
    IsQuasiCompact B S hS (q ≫ ι) ↔ IsQuasiCompact B S hS q :=
  ⟨fun hq ↦ isQuasiCompact_of_isPullback B S hS
      (IsPullback.of_horiz_isIso (fst := 𝟙 X) (snd := q) (f := q ≫ ι) (g := ι) ⟨by simp⟩) hq,
    fun hq ↦ isQuasiCompact_of_isPullback B S hS
      (IsPullback.of_horiz_isIso (fst := 𝟙 X) (snd := q ≫ ι) (f := q) (g := inv ι)
        ⟨by simp⟩) hq⟩

variable (f : X ⟶ Y) (f' : X' ⟶ Y')

/-- If `e₁ ≫ f' = f ≫ e₂` with isomorphisms `e₁` and `e₂`, then `f' = e₁⁻¹ ≫ f ≫ e₂`. -/
private theorem eq_inv_comp_comp_of_arrowIso (e₁ : X ⟶ X') (e₂ : Y ⟶ Y') [IsIso e₁] [IsIso e₂]
    (w : e₁ ≫ f' = f ≫ e₂) : f' = inv e₁ ≫ f ≫ e₂ := by
  rw [← w, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]

/-- A morphism isomorphic to a quasi-compact morphism is quasi-compact. -/
theorem isQuasiCompact_of_arrowIso (e₁ : X ⟶ X') (e₂ : Y ⟶ Y') [IsIso e₁] [IsIso e₂]
    (w : e₁ ≫ f' = f ≫ e₂) (hf : IsQuasiCompact B S hS f) :
    IsQuasiCompact B S hS f' := by
  rw [eq_inv_comp_comp_of_arrowIso B S hS f f' e₁ e₂ w]
  exact isQuasiCompact_isIso_comp B S hS (inv e₁)
    ((isQuasiCompact_comp_isIso_iff B S hS f e₂).2 hf)

/-- A morphism isomorphic to a quasi-separated morphism is quasi-separated. -/
theorem isQuasiSeparated_of_arrowIso (e₁ : X ⟶ X') (e₂ : Y ⟶ Y') [IsIso e₁] [IsIso e₂]
    (w : e₁ ≫ f' = f ≫ e₂) (hf : IsQuasiSeparated B S hS f) :
    IsQuasiSeparated B S hS f' := by
  change IsQuasiCompact B S hS (pullback.diagonal f')
  rw [pullback_diagonal_eq_of_arrowIso f f' e₁ e₂ w]
  exact isQuasiCompact_isIso_comp B S hS (inv e₁)
    ((isQuasiCompact_comp_isIso_iff B S hS (pullback.diagonal f) _).2 hf)

/-- A morphism isomorphic to a separated morphism is separated. -/
theorem isSeparated_of_arrowIso (e₁ : X ⟶ X') (e₂ : Y ⟶ Y') [IsIso e₁] [IsIso e₂]
    (w : e₁ ≫ f' = f ≫ e₂) (hf : IsSeparated B S hS f) : IsSeparated B S hS f' := by
  change IsClosedImmersion B S hS (pullback.diagonal f')
  rw [pullback_diagonal_eq_of_arrowIso f f' e₁ e₂ w]
  exact MorphismProperty.RespectsIso.precomp _ (inv e₁) _
    (MorphismProperty.RespectsIso.postcomp _ _ _ hf)

/-- A morphism isomorphic to a morphism locally of finite type is locally of finite type. -/
theorem isLocallyOfFiniteType_of_arrowIso (e₁ : X ⟶ X') (e₂ : Y ⟶ Y') [IsIso e₁] [IsIso e₂]
    (w : e₁ ≫ f' = f ≫ e₂) (hf : IsLocallyOfFiniteType B S hS f) :
    IsLocallyOfFiniteType B S hS f' := by
  rw [eq_inv_comp_comp_of_arrowIso B S hS f f' e₁ e₂ w]
  exact (holdsOnEveryEtaleChart_iso_comp_iff B S hS _ (inv e₁) (f ≫ e₂)).2
    ((holdsOnEveryEtaleChart_comp_iso_iff B S hS _ f e₂).2 hf)

/-- A morphism isomorphic to a morphism of finite type is of finite type. -/
theorem isFiniteType_of_arrowIso (e₁ : X ⟶ X') (e₂ : Y ⟶ Y') [IsIso e₁] [IsIso e₂]
    (w : e₁ ≫ f' = f ≫ e₂) (hf : IsFiniteType B S hS f) : IsFiniteType B S hS f' :=
  ⟨isLocallyOfFiniteType_of_arrowIso B S hS f f' e₁ e₂ w hf.1,
    isQuasiCompact_of_arrowIso B S hS f f' e₁ e₂ w hf.2⟩

/-- A morphism isomorphic to a universally closed morphism is universally closed. -/
theorem universallyClosed_of_arrowIso (e₁ : X ⟶ X') (e₂ : Y ⟶ Y') [IsIso e₁] [IsIso e₂]
    (w : e₁ ≫ f' = f ≫ e₂) (hf : UniversallyClosed B S hS f) :
    UniversallyClosed B S hS f' := by
  intro Z hZ g
  have hsq : IsPullback (pullback.fst (g ≫ inv e₂) f)
      (pullback.snd (g ≫ inv e₂) f ≫ e₁) g f' :=
    (IsPullback.of_hasPullback (g ≫ inv e₂) f).of_iso (Iso.refl _) (Iso.refl _) (asIso e₁)
      (asIso e₂) (by simp) (by simp) (by simp) (by simpa using w.symm)
  exact isClosedMap_pointsMap_of_comp_isIso B S hS hsq.isoPullback.inv
    hsq.isoPullback_inv_fst (hf Z hZ (g ≫ inv e₂))

/-- A morphism isomorphic to a proper morphism is proper. -/
theorem isProper_of_arrowIso (e₁ : X ⟶ X') (e₂ : Y ⟶ Y') [IsIso e₁] [IsIso e₂]
    (w : e₁ ≫ f' = f ≫ e₂) (hf : IsProper B S hS f) : IsProper B S hS f' :=
  ⟨isSeparated_of_arrowIso B S hS f f' e₁ e₂ w hf.1,
    isFiniteType_of_arrowIso B S hS f f' e₁ e₂ w hf.2.1,
    universallyClosed_of_arrowIso B S hS f f' e₁ e₂ w hf.2.2⟩

end ArrowIso

section Iso

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y X' Y' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `ι` be an isomorphism. Then `q ≫ ι` is separated if and only if `q` is. -/
theorem isSeparated_comp_isIso_iff (q : X ⟶ Y) (ι : Y ⟶ Y') [IsIso ι] :
    IsSeparated B S hS (q ≫ ι) ↔ IsSeparated B S hS q :=
  ⟨isSeparated_of_arrowIso B S hS (q ≫ ι) q (𝟙 X) (inv ι) (by simp),
    isSeparated_of_arrowIso B S hS q (q ≫ ι) (𝟙 X) ι (by simp)⟩

/-- Let `e` be an isomorphism. Then `e ≫ q` is separated if and only if `q` is. -/
theorem isSeparated_isIso_comp_iff (e : X ⟶ X') [IsIso e] (q : X' ⟶ Y) :
    IsSeparated B S hS (e ≫ q) ↔ IsSeparated B S hS q :=
  ⟨isSeparated_of_arrowIso B S hS (e ≫ q) q e (𝟙 Y) (by simp),
    isSeparated_of_arrowIso B S hS q (e ≫ q) (inv e) (𝟙 Y) (by simp)⟩

/-- Let `ι` be an isomorphism. Then `q ≫ ι` is of finite type if and only if `q` is. -/
theorem isFiniteType_comp_isIso_iff (q : X ⟶ Y) (ι : Y ⟶ Y') [IsIso ι] :
    IsFiniteType B S hS (q ≫ ι) ↔ IsFiniteType B S hS q :=
  ⟨isFiniteType_of_arrowIso B S hS (q ≫ ι) q (𝟙 X) (inv ι) (by simp),
    isFiniteType_of_arrowIso B S hS q (q ≫ ι) (𝟙 X) ι (by simp)⟩

/-- Let `e` be an isomorphism. Then `e ≫ q` is of finite type if and only if `q` is. -/
theorem isFiniteType_isIso_comp_iff (e : X ⟶ X') [IsIso e] (q : X' ⟶ Y) :
    IsFiniteType B S hS (e ≫ q) ↔ IsFiniteType B S hS q :=
  ⟨isFiniteType_of_arrowIso B S hS (e ≫ q) q e (𝟙 Y) (by simp),
    isFiniteType_of_arrowIso B S hS q (e ≫ q) (inv e) (𝟙 Y) (by simp)⟩

/-- Let `ι` be an isomorphism. Then `q ≫ ι` is proper if and only if `q` is. -/
theorem isProper_comp_isIso_iff (q : X ⟶ Y) (ι : Y ⟶ Y') [IsIso ι] :
    IsProper B S hS (q ≫ ι) ↔ IsProper B S hS q :=
  ⟨isProper_of_arrowIso B S hS (q ≫ ι) q (𝟙 X) (inv ι) (by simp),
    isProper_of_arrowIso B S hS q (q ≫ ι) (𝟙 X) ι (by simp)⟩

/-- Let `e` be an isomorphism. Then `e ≫ q` is proper if and only if `q` is. -/
theorem isProper_isIso_comp_iff (e : X ⟶ X') [IsIso e] (q : X' ⟶ Y) :
    IsProper B S hS (e ≫ q) ↔ IsProper B S hS q :=
  ⟨isProper_of_arrowIso B S hS (e ≫ q) q e (𝟙 Y) (by simp),
    isProper_of_arrowIso B S hS q (e ≫ q) (inv e) (𝟙 Y) (by simp)⟩

end Iso

/-! ### Extension to a larger base -/

section Relocalize

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (S' : Scheme.{u}) (hS' : B.Contains S') (k : B.obj hS ⟶ B.obj hS')

/-- The extension of a presheaf to a larger base is quasi-compact if and only if the presheaf is. -/
theorem isQuasiCompactSpace_relocalize_iff (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    IsQuasiCompactSpace B S' hS' ((OverShriek.relocalizePresheafFunctor k).obj F) ↔
      IsQuasiCompactSpace B S hS F := by
  have _ : MorphismProperty.RespectsIso (@AlgebraicGeometry.Etale.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have _ : MorphismProperty.RespectsIso (@AlgebraicGeometry.Surjective.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  constructor
  · rintro ⟨U', a', hU', hsurj', hetale'⟩
    obtain ⟨ψ, hψ, a, rfl⟩ := exists_relocalizeChart B S S' hS hS' k U' a'
    have hsurj : (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Surjective.{u}) (BigFppfOver.toScheme B S hS)).presheaf a :=
      (presheaf_relocalizeChart_iff B S S' hS hS' k _ a).1
        ((MorphismProperty.cancel_left_of_respectsIso _ _ _).1 hsurj')
    have hetale : (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Etale.{u}) (BigFppfOver.toScheme B S hS)).presheaf a :=
      (presheaf_relocalizeChart_iff B S S' hS hS' k _ a).1
        ((MorphismProperty.cancel_left_of_respectsIso _ _ _).1
          (presheaf_etale_of_isEtale B S' hS' hetale'))
    exact ⟨Over.mk ψ, a, hU', hsurj, isEtale_of_presheaf_etale B S hS hetale⟩
  · rintro ⟨U, a, hU, hsurj, hetale⟩
    refine ⟨(Over.map k).obj U, relocalizeChart B S S' hS hS' k a, hU,
      (presheaf_relocalizeChart_iff B S S' hS hS' k _ a).2 hsurj,
      isEtale_of_presheaf_etale B S' hS'
        ((presheaf_relocalizeChart_iff B S S' hS hS' k _ a).2
          (presheaf_etale_of_isEtale B S hS hetale))⟩

/-- Let `f : X ⟶ Y` be a quasi-compact morphism of presheaves over `S`. The base change of its
extension to `S'` along a morphism from a quasi-compact scheme is quasi-compact. -/
private theorem isQuasiCompactSpace_pullback_relocalizeMap {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : X ⟶ Y} (hf : IsQuasiCompact B S hS f) {U : BigFppfOver B S' hS'}
    (hU : CompactSpace ((BigFppfOver.toScheme B S' hS').obj U))
    (a : yoneda.obj U ⟶ (OverShriek.relocalizePresheafFunctor k).obj Y) :
    IsQuasiCompactSpace B S' hS'
      (pullback a ((OverShriek.relocalizePresheafFunctor k).map f)) := by
  let Λ := OverShriek.relocalizePresheafFunctor k
  obtain ⟨ψ, hψ, b, hb⟩ := exists_relocalizeChart B S S' hS hS' k U a
  let e : yoneda.obj U ≅ Λ.obj (yoneda.obj (Over.mk ψ)) :=
    yoneda.mapIso (asIso (relocalizeBaseHom B S S' hS hS' k hψ)) ≪≫
      (relocalizedYonedaIso B (B.obj hS) (B.obj hS') k (Over.mk ψ)).symm
  have ha : e.inv ≫ a = Λ.map b := by
    rw [Iso.inv_comp_eq, hb]
    simp [e, relocalizeChart, Λ]
  have hsq : IsPullback (Λ.map (pullback.fst b f) ≫ e.inv) (Λ.map (pullback.snd b f)) a
      (Λ.map f) :=
    ((IsPullback.of_hasPullback b f).map Λ).of_iso (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp [ha]) (by simp)
  exact IsQuasiCompactSpace.of_iso B S' hS'
    ((isQuasiCompactSpace_relocalize_iff B S hS S' hS' k (pullback b f)).2
      (hf (yoneda.obj (Over.mk ψ)) (isAlgebraicSpace_yoneda B S hS (Over.mk ψ))
        (isQuasiCompactSpace_yoneda_obj B S hS hU) b))
    hsq.isoPullback

/-- The extension of a morphism to a larger base is quasi-compact if and only if the morphism is. -/
theorem isQuasiCompact_relocalize_iff {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) :
    IsQuasiCompact B S' hS' ((OverShriek.relocalizePresheafFunctor k).map f) ↔
      IsQuasiCompact B S hS f := by
  have _ : MorphismProperty.RespectsIso (@AlgebraicGeometry.Etale.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  set Λ := OverShriek.relocalizePresheafFunctor k
  constructor
  · intro hbig Z hZ hqc g
    refine (isQuasiCompactSpace_relocalize_iff B S hS S' hS' k (pullback g f)).1
      (IsQuasiCompactSpace.of_iso B S' hS'
        (hbig (Λ.obj Z) (isAlgebraicSpace_relocalize B (B.obj hS) (B.obj hS') k Z hZ)
          ((isQuasiCompactSpace_relocalize_iff B S hS S' hS' k Z).2 hqc) (Λ.map g))
        (PreservesPullback.iso Λ g f).symm)
  · intro hsmall Z' hZ' hqc' g'
    obtain ⟨U', a', hU', hsurj', hetale'⟩ := hqc'
    refine IsQuasiCompactSpace.of_surjective_etale B S' hS'
      (presheaf_of_isPullback B S' hS'
        (IsPullback.of_hasPullback a' (pullback.fst g' (Λ.map f))) hsurj')
      (presheaf_of_isPullback B S' hS'
        (IsPullback.of_hasPullback a' (pullback.fst g' (Λ.map f)))
        (presheaf_etale_of_isEtale B S' hS' hetale')) ?_
    exact isQuasiCompactSpace_of_iso B S' hS' (pullbackRightPullbackFstIso g' (Λ.map f) a').symm
      (isQuasiCompactSpace_pullback_relocalizeMap B S hS S' hS' k hsmall hU' (a' ≫ g'))

/-- The extension of a morphism to a larger base is quasi-separated if and only if the morphism is.
-/
theorem isQuasiSeparated_relocalize_iff {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) :
    IsQuasiSeparated B S' hS' ((OverShriek.relocalizePresheafFunctor k).map f) ↔
      IsQuasiSeparated B S hS f := by
  change IsQuasiCompact B S' hS'
      (pullback.diagonal ((OverShriek.relocalizePresheafFunctor k).map f)) ↔ _
  rw [← OverShriek.relocalize_map_diagonal, isQuasiCompact_comp_isIso_iff]
  exact isQuasiCompact_relocalize_iff B S hS S' hS' k (pullback.diagonal f)

/-- The extension of a morphism to a larger base is locally of finite type if and only if the
morphism is. -/
theorem isLocallyOfFiniteType_relocalize_iff {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Y) :
    IsLocallyOfFiniteType B S' hS' ((OverShriek.relocalizePresheafFunctor k).map f) ↔
      IsLocallyOfFiniteType B S hS f :=
  holdsOnEveryEtaleChart_relocalizeMap_iff B S S' hS hS' k _ f

/-- The extension of a morphism to a larger base is of finite type if and only if the morphism is.
-/
theorem isFiniteType_relocalize_iff {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) :
    IsFiniteType B S' hS' ((OverShriek.relocalizePresheafFunctor k).map f) ↔
      IsFiniteType B S hS f :=
  and_congr (isLocallyOfFiniteType_relocalize_iff B S hS S' hS' k f)
    (isQuasiCompact_relocalize_iff B S hS S' hS' k f)

/-- Let `q ∘ u = v ∘ p` with `u` surjective, `v` injective, and the topologies of the sources of `u`
and `v` induced from their targets. If `q` is a closed map, then so is `p`. -/
private theorem isClosedMap_of_isClosedMap_of_topology_eq_induced {A C A' C' : Type*}
    [tA : TopologicalSpace A] [tC : TopologicalSpace C] [tA' : TopologicalSpace A']
    [tC' : TopologicalSpace C'] (u : A → A') (v : C → C') (hu : Function.Surjective u)
    (hv : Function.Injective v) (htA : tA = TopologicalSpace.induced u tA')
    (htC : tC = TopologicalSpace.induced v tC') (p : A → C) (q : A' → C')
    (hcomm : ∀ a, q (u a) = v (p a)) (hq : IsClosedMap q) : IsClosedMap p := by
  subst htA
  subst htC
  intro D hD
  obtain ⟨E, hE, hEeq⟩ := isClosed_induced_iff.1 hD
  refine isClosed_induced_iff.2 ⟨q '' E, hq E hE, ?_⟩
  rw [← hEeq]
  ext c
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, hxc⟩
    obtain ⟨a, rfl⟩ := hu x
    exact ⟨a, hx, hv ((hcomm a).symm.trans hxc)⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨u a, ha, hcomm a⟩

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A morphism of algebraic spaces is closed if its extension to a larger base is closed. -/
theorem isClosedMorphism_of_relocalize (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (hf : IsClosedMorphism B S' hS' ((OverShriek.relocalizePresheafFunctor k).map f)) :
    IsClosedMorphism B S hS f :=
  isClosedMap_of_isClosedMap_of_topology_eq_induced (relocalizedPointsMap B S S' hS hS' k X)
    (relocalizedPointsMap B S S' hS hS' k Y)
    (relocalizedPointsMap_surjective B S S' hS hS' k X)
    (relocalizedPointsMap_injective B S S' hS hS' k Y)
    (pointTopology_eq_induced_relocalizedPointsMap B S hS S' hS' k X hX)
    (pointTopology_eq_induced_relocalizedPointsMap B S hS S' hS' k Y hY)
    _ _ (fun x ↦ (relocalizedPointsMap_naturality B S S' hS hS' k f x).symm) hf

/-- A morphism of algebraic spaces is universally closed if its extension to a larger base is. -/
theorem universallyClosed_of_relocalize (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (hf : UniversallyClosed B S' hS' ((OverShriek.relocalizePresheafFunctor k).map f)) :
    UniversallyClosed B S hS f := by
  set Λ := OverShriek.relocalizePresheafFunctor k
  intro Z hZ g
  refine isClosedMorphism_of_relocalize B S hS S' hS' k
    (isAlgebraicSpace_pullback B S hS g f hZ hX hY) hZ _ ?_
  have key := hf (Λ.obj Z) (isAlgebraicSpace_relocalize B (B.obj hS) (B.obj hS') k Z hZ)
    (Λ.map g)
  change IsClosedMap (pointsMap B S' hS' _ (Λ.map (pullback.fst g f)))
  rw [← PreservesPullback.iso_hom_fst Λ g f, pointsMap_comp]
  exact IsClosedMap.comp key
    (isClosedMap_pointsMap_of_isIso B S' hS' (PreservesPullback.iso Λ g f).hom)

/-- The extension of a morphism of algebraic spaces to a larger base is universally closed if and
only if the morphism is. -/
theorem universallyClosed_relocalize_iff (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) :
    UniversallyClosed B S' hS' ((OverShriek.relocalizePresheafFunctor k).map f) ↔
      UniversallyClosed B S hS f :=
  ⟨universallyClosed_of_relocalize B S hS S' hS' k hX hY f,
    universallyClosed_relocalize B S hS S' hS' k hX hY f⟩

/-- The extension of a morphism of algebraic spaces to a larger base is proper if and only if the
morphism is. -/
theorem isProper_relocalize_iff (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) :
    IsProper B S' hS' ((OverShriek.relocalizePresheafFunctor k).map f) ↔
      IsProper B S hS f :=
  and_congr
    ⟨fun hsep ↦ isSeparated_of_relocalize B S hS hS' k
        (relativelyRepresentable_pullbackDiagonal B S hS f hX) hsep,
      fun hsep ↦ isSeparated_relocalize B S hS hS' k hsep⟩
    (and_congr (isFiniteType_relocalize_iff B S hS S' hS' k f)
      (universallyClosed_relocalize_iff B S hS S' hS' k hX hY f))

end Relocalize

/-! ### The structure morphism -/

section Structural

variable (B : BigFppfSite.{u}) (W S : Scheme.{u}) (hW : B.Contains W) (hS : B.Contains S)
  (h : B.obj hW ⟶ B.obj hS)

/-- An algebraic space over `W` is proper over `W` as a space over `S` if and only if it is proper
over `W`. -/
theorem isProper_relocalizeToYoneda_iff (F : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B W hW F) :
    IsProper B S hS (OverShriek.relocalizeToYoneda h F) ↔
      IsProper B W hW (toYonedaId B W hW F) := by
  have _ := isIso_relocalizeToYoneda_yonedaId B W S hW hS h
  rw [← relocalizeToYoneda_naturality B W S hW hS h (Space.toYonedaId B W hW F),
    isProper_comp_isIso_iff]
  exact isProper_relocalize_iff B W hW S hS h hF
    (isAlgebraicSpace_yoneda B W hW (Over.mk (𝟙 (B.obj hW)))) (toYonedaId B W hW F)

/-- An algebraic space over `W` is separated over `W` as a space over `S` if and only if it is
separated over `W`. -/
theorem isSeparated_relocalizeToYoneda_iff (F : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B W hW F) :
    IsSeparated B S hS (OverShriek.relocalizeToYoneda h F) ↔
      IsSeparated B W hW (toYonedaId B W hW F) := by
  have _ := isIso_relocalizeToYoneda_yonedaId B W S hW hS h
  rw [← relocalizeToYoneda_naturality B W S hW hS h (Space.toYonedaId B W hW F),
    isSeparated_comp_isIso_iff]
  exact ⟨fun hsep ↦ isSeparated_of_relocalize B W hW hS h
      (relativelyRepresentable_pullbackDiagonal B W hW (toYonedaId B W hW F) hF) hsep,
    fun hsep ↦ isSeparated_relocalize B W hW hS h hsep⟩

/-- A presheaf over `W` is of finite type over `W` as a presheaf over `S` if and only if it is of
finite type over `W`. -/
theorem isFiniteType_relocalizeToYoneda_iff (F : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u) :
    IsFiniteType B S hS (OverShriek.relocalizeToYoneda h F) ↔
      IsFiniteType B W hW (toYonedaId B W hW F) := by
  have _ := isIso_relocalizeToYoneda_yonedaId B W S hW hS h
  rw [← relocalizeToYoneda_naturality B W S hW hS h (Space.toYonedaId B W hW F),
    isFiniteType_comp_isIso_iff]
  exact isFiniteType_relocalize_iff B W hW S hS h (toYonedaId B W hW F)

end Structural

end AlgebraicGeometry.Space

end
