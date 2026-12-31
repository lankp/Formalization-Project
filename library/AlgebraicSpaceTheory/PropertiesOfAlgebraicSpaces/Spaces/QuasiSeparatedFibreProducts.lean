/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiSeparatedFibreProducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Sites.LocalSite
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# Quasi-separated algebraic spaces and fibre products of schemes

For an algebraic space `X` over a scheme `S` the following are equivalent (Stacks 0AHR):

1. `X` is quasi-separated;
2. `U ×_X V` is a quasi-compact scheme for all quasi-compact schemes `U` and `V` over `X`;
3. `U ×_X V` is a quasi-compact scheme for all affine schemes `U` and `V` over `X`.

## Main results

* `AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_iff_compactSpace_pullback`: (1) and (2).
* `AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_iff_compactSpace_pullback_affine`: (1) and
  (3).

## References

* [Stacks Project, Tag 0AHR](https://stacks.math.columbia.edu/tag/0AHR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

open DCAG.Spaces

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Suppose that `U ×_X V` is a quasi-compact scheme for all affine schemes `U` and `V` over `X`,
where `X` is a presheaf over `S`. Then the same holds for `X` as a presheaf over the terminal
scheme. -/
private theorem exists_compactSpace_isoPullback_viewOverIntegers
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hqc : ∀ (U V : BigFppfOver B S hS) (f : yoneda.obj U ⟶ X) (g : yoneda.obj V ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj U) →
      IsAffine ((BigFppfOver.toScheme B S hS).obj V) →
      ∃ W : BigFppfOver B S hS,
        CompactSpace ((BigFppfOver.toScheme B S hS).obj W) ∧
        Nonempty (yoneda.obj W ≅ pullback f g))
    (T₁ T₂ : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)
    (hT₁ : IsAffine ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj T₁))
    (hT₂ : IsAffine ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj T₂))
    (a : yoneda.obj T₁ ⟶ viewOverIntegers B S hS X)
    (b : yoneda.obj T₂ ⟶ viewOverIntegers B S hS X) :
    ∃ W : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal,
      CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj W) ∧
      Nonempty (yoneda.obj W ≅ pullback a b) := by
  let base : B.obj hS ⟶ B.obj B.contains_terminal := ⟨terminal.from S⟩
  let R := OverShriek.relocalizePresheafFunctor base
  obtain ⟨ψ₁, hψ₁, σ₁, ha⟩ := OverShriek.exists_eq_relocalizeYonedaFactorIso_comp base a
  obtain ⟨ψ₂, hψ₂, σ₂, hb⟩ := OverShriek.exists_eq_relocalizeYonedaFactorIso_comp base b
  obtain ⟨W, hW, ⟨eW⟩⟩ := hqc (Over.mk ψ₁) (Over.mk ψ₂) σ₁ σ₂ hT₁ hT₂
  let eChange : pullback a b ≅ pullback (R.map σ₁) (R.map σ₂) := by
    rw [ha, hb]
    exact HasLimit.isoOfNatIso (cospanExt (OverShriek.relocalizeYonedaFactorIso base hψ₁)
      (OverShriek.relocalizeYonedaFactorIso base hψ₂) (Iso.refl _) (by simp [R]) (by simp [R]))
  exact ⟨(Over.map base).obj W, hW,
    ⟨((OverShriek.relocalizeYonedaIso base).app W).symm ≪≫ R.mapIso eW ≪≫
      PreservesPullback.iso R σ₁ σ₂ ≪≫ eChange.symm⟩⟩

/-- The equalizer of two morphisms `W ⟶ T` to an affine scheme is a closed subscheme of `W`. -/
private theorem isClosedImmersion_toScheme_map_equalizer_ι {W T : BigFppfOver B S hS}
    (w₁ w₂ : W ⟶ T) [HasEqualizer w₁ w₂] (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj T)) :
    AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (equalizer.ι w₁ w₂)) := by
  let L : BigFppfOver B S hS ⥤ Over S := Over.post B.inclusion
  have : PreservesFiniteLimits B.inclusion :=
    preservesFiniteLimits_of_preservesTerminal_and_pullbacks B.inclusion
  have : PreservesFiniteLimits L :=
    PreservesFiniteLimits.overPost (F := B.inclusion) (X := B.obj hS)
  have : IsAffine (L.obj T).left := hT
  have : AlgebraicGeometry.IsSeparated (L.obj T).hom := inferInstance
  have h : (L.map (equalizer.ι w₁ w₂)).left =
      (PreservesEqualizer.iso L w₁ w₂).hom.left ≫ (equalizer.ι (L.map w₁) (L.map w₂)).left := by
    rw [← Over.comp_left, PreservesEqualizer.iso_hom, equalizerComparison_comp_π]
  change AlgebraicGeometry.IsClosedImmersion (L.map (equalizer.ι w₁ w₂)).left
  rw [h]
  infer_instance

/-- Let `a, b : T ⟶ X` be morphisms from an affine scheme such that `T ×_X T` is a quasi-compact
scheme. Then the base change of the diagonal of `X` along `(a, b)` is quasi-compact. -/
private theorem compactSpace_of_isPullback_diag {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {P T W : BigFppfOver B S hS} (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj T))
    (hW : CompactSpace ((BigFppfOver.toScheme B S hS).obj W)) {a b : yoneda.obj T ⟶ X}
    (e : yoneda.obj W ≅ pullback a b) {p : yoneda.obj P ⟶ X} {i : P ⟶ T}
    (h : IsPullback p (yoneda.map i) (diag X) (prod.lift a b)) :
    CompactSpace ((BigFppfOver.toScheme B S hS).obj P) := by
  have : HasFiniteLimits (BigFppfOver B S hS) := hasFiniteLimits_of_hasTerminal_and_pullbacks
  obtain ⟨w₁, hw₁⟩ := yoneda.map_surjective (e.hom ≫ pullback.fst a b)
  obtain ⟨w₂, hw₂⟩ := yoneda.map_surjective (e.hom ≫ pullback.snd a b)
  have hpb : IsPullback (yoneda.map w₁) (yoneda.map w₂) a b := IsPullback.of_iso_pullback
    ⟨by rw [hw₁, hw₂, Category.assoc, Category.assoc, pullback.condition]⟩ e hw₁.symm hw₂.symm
  have hE : IsPullback (equalizer.ι (yoneda.map w₁) (yoneda.map w₂) ≫ (yoneda.map w₁ ≫ a))
      (equalizer.ι (yoneda.map w₁) (yoneda.map w₂) ≫ yoneda.map w₁) (diag X) (prod.lift a b) := by
    simpa [Category.assoc] using (Limits.isPullback_equalizer_prod
      (yoneda.map w₁) (yoneda.map w₂)).paste_horiz (isPullback_diag_prodMap hpb)
  have := isClosedImmersion_toScheme_map_equalizer_ι B S hS w₁ w₂ hT
  exact compactSpace_of_iso ((BigFppfOver.toScheme B S hS).mapIso (yoneda.preimageIso
      (h.isoIsPullback _ _ hE ≪≫ (PreservesEqualizer.iso yoneda w₁ w₂).symm)).symm)
    (QuasiCompact.compactSpace_of_compactSpace
      ((BigFppfOver.toScheme B S hS).map (equalizer.ι w₁ w₂)))

/-- If `T ×_X T` is a quasi-compact scheme for every pair of morphisms from an affine scheme `T` to
an algebraic space `X`, then the diagonal of `X` is quasi-compact. -/
private theorem presheaf_quasiCompact_diag {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X)
    (hqc : ∀ (T : BigFppfOver B S hS) (a b : yoneda.obj T ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj T) →
      ∃ W : BigFppfOver B S hS, CompactSpace ((BigFppfOver.toScheme B S hS).obj W) ∧
        Nonempty (yoneda.obj W ≅ pullback a b)) :
    (MorphismProperty.inverseImage (@QuasiCompact.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (diag X) := by
  let Q := BigFppfOver.toScheme B S hS
  have : MorphismProperty.RespectsIso @QuasiCompact.{u} :=
    (inferInstance : MorphismProperty.IsStableUnderBaseChange @QuasiCompact.{u}).respectsIso
  have := MorphismProperty.RespectsIso.inverseImage @QuasiCompact.{u} Q
  have hdiag := hX.diagonal_representable
  refine MorphismProperty.relative.of_exists fun {T} g ↦
    ⟨hdiag.pullback g, hdiag.fst g, hdiag.snd g, hdiag.isPullback g, ?_⟩
  change QuasiCompact (Q.map (hdiag.snd g))
  rw [quasiCompact_iff_forall_isAffineOpen]
  intro V hV
  let i := openSiteObjectHom B S hS T V
  obtain ⟨W, hW, ⟨e⟩⟩ := hqc _ ((yoneda.map i ≫ g) ≫ prod.fst) ((yoneda.map i ≫ g) ≫ prod.snd) hV
  have hsq := IsPullback.of_hasPullback (hdiag.snd g) i
  have hpair : prod.lift ((yoneda.map i ≫ g) ≫ prod.fst) ((yoneda.map i ≫ g) ≫ prod.snd) =
      yoneda.map i ≫ g := by
    apply prod.hom_ext <;> simp
  have h : IsPullback (yoneda.map (pullback.fst (hdiag.snd g) i) ≫ hdiag.fst g)
      (yoneda.map (pullback.snd (hdiag.snd g) i)) (diag X) (prod.lift _ _) :=
    hpair ▸ (hsq.map yoneda).paste_horiz (hdiag.isPullback g)
  exact isCompact_iff_compactSpace.2
    (compactSpace_of_iso (pullbackRestrictIsoRestrict (Q.map (hdiag.snd g)) V)
      (compactSpace_of_iso (hsq.map Q).isoPullback
        (compactSpace_of_isPullback_diag B S hS (T := openSiteObject B S hS T V) hV hW e h)))

/-- If the fibre product `U ×_X V` of any two affine schemes over `X` is a quasi-compact scheme,
then `X` is quasi-separated over `Spec ℤ` ([Stacks, Tag 0AHR], (3) implies (1)). -/
private theorem isAbsolutelyQuasiSeparated_of_affine_pullbacks
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hqc : ∀ (U V : BigFppfOver B S hS) (f : yoneda.obj U ⟶ X) (g : yoneda.obj V ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj U) →
      IsAffine ((BigFppfOver.toScheme B S hS).obj V) →
      ∃ W : BigFppfOver B S hS,
        CompactSpace ((BigFppfOver.toScheme B S hS).obj W) ∧
        Nonempty (yoneda.obj W ≅ pullback f g)) :
    IsAbsolutelyQuasiSeparated B S hS X :=
  presheaf_quasiCompact_diag B _ B.contains_terminal
    (isAlgebraicSpace_viewOver B S (⊤_ Scheme.{u}) hS B.contains_terminal ⟨terminal.from S⟩ X hX)
      fun T a b hT ↦
      exists_compactSpace_isoPullback_viewOverIntegers B S hS hqc T T hT hT a b

/-- An algebraic space `X` is quasi-separated if and only if `U ×_X V` is a quasi-compact scheme for
all quasi-compact schemes `U` and `V` over `X` (Stacks 0AHR, (1) and (2)). -/
@[stacks 0AHR "equivalence of (1) and (2)"]
theorem isAbsolutelyQuasiSeparated_iff_compactSpace_pullback
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X) :
    IsAbsolutelyQuasiSeparated B S hS X ↔
      ∀ (U V : BigFppfOver B S hS)
        (f : yoneda.obj U ⟶ X) (g : yoneda.obj V ⟶ X),
        CompactSpace ((BigFppfOver.toScheme B S hS).obj U) →
        CompactSpace ((BigFppfOver.toScheme B S hS).obj V) →
        ∃ W : BigFppfOver B S hS,
          CompactSpace ((BigFppfOver.toScheme B S hS).obj W) ∧
          Nonempty (yoneda.obj W ≅ pullback f g) := by
  refine ⟨fun h U V f g hU hV ↦ ?_, fun h ↦ ?_⟩
  · have hrep := hX.diagonal_representable.of_diag f
    have hpb := hrep.isPullback' g
    exact ⟨hrep.pullback g,
      compactSpace_of_isAbsolutelyQuasiSeparated B S hS h hpb hU hV, ⟨hpb.isoPullback⟩⟩
  · exact isAbsolutelyQuasiSeparated_of_affine_pullbacks B S hS hX fun U V f g _ _ ↦
      h U V f g (Scheme.compactSpace_of_isAffine _) (Scheme.compactSpace_of_isAffine _)

/-- An algebraic space `X` is quasi-separated if and only if `U ×_X V` is a quasi-compact scheme for
all affine schemes `U` and `V` over `X` (Stacks 0AHR, (1) and (3)). -/
@[stacks 0AHR "equivalence of (1) and (3)"]
theorem isAbsolutelyQuasiSeparated_iff_compactSpace_pullback_affine
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X) :
    IsAbsolutelyQuasiSeparated B S hS X ↔
      ∀ (U V : BigFppfOver B S hS)
        (f : yoneda.obj U ⟶ X) (g : yoneda.obj V ⟶ X),
        IsAffine ((BigFppfOver.toScheme B S hS).obj U) →
        IsAffine ((BigFppfOver.toScheme B S hS).obj V) →
        ∃ W : BigFppfOver B S hS,
          CompactSpace ((BigFppfOver.toScheme B S hS).obj W) ∧
          Nonempty (yoneda.obj W ≅ pullback f g) := by
  refine ⟨fun h U V f g hU hV ↦ ?_,
    isAbsolutelyQuasiSeparated_of_affine_pullbacks B S hS hX⟩
  exact (isAbsolutelyQuasiSeparated_iff_compactSpace_pullback B S hS X hX).mp h U V f g
    (Scheme.compactSpace_of_isAffine _) (Scheme.compactSpace_of_isAffine _)

end AlgebraicGeometry.Space
