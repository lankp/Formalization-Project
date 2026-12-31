/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiAffineTfae.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiAffine
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import SchemeTheory.MorphismsOfSchemes.Affine.QuasiAffine
public import SchemeTheory.MorphismsOfSchemes.Affine.QuasiAffineStability

/-!
# Quasi-affine morphisms of algebraic spaces: base change and charts

## Main results

* `AlgebraicGeometry.Scheme.isQuasiAffine_of_isQuasiAffineHom`,
  `AlgebraicGeometry.isQuasiAffineHom_of_isQuasiAffine`: a morphism of schemes with affine target is
  quasi-affine if and only if its source is quasi-affine.
* `AlgebraicGeometry.Space.IsQuasiAffineHom.of_isPullback`: quasi-affine morphisms are stable under
  base change.
* `AlgebraicGeometry.Space.isQuasiAffineHom_of_presheaf`: a morphism whose represented base changes
  are quasi-affine is quasi-affine.
* `AlgebraicGeometry.Space.exists_etaleChart_isQuasiAffineHom_of_presheaf`,
  `AlgebraicGeometry.Space.exists_isZariskiCover_isQuasiAffineHom`: such a morphism on an étale
  chart, and a quasi-affine morphism on a Zariski covering of the target.

## References

* [Stacks Project, Tag 03WM](https://stacks.math.columbia.edu/tag/03WM)
* [Stacks Project, Tag 03WO](https://stacks.math.columbia.edu/tag/03WO)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The source of a quasi-affine morphism with affine target is quasi-affine. -/
theorem Scheme.isQuasiAffine_of_isQuasiAffineHom {W Z : Scheme.{u}} (p : W ⟶ Z)
    (hp : IsQuasiAffineHom p) (hZ : IsAffine Z) : Scheme.IsQuasiAffine W := by
  have := hp
  have := hZ
  have h : Scheme.IsQuasiAffine (p ⁻¹ᵁ (⊤ : Z.Opens)).toScheme :=
    IsQuasiAffineHom.isQuasiAffine_preimage ⊤ (isAffineOpen_top Z)
  rw [show (p ⁻¹ᵁ (⊤ : Z.Opens)) = ⊤ from by simp] at h
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace p
  exact Scheme.IsQuasiAffine.of_isImmersion W.topIso.inv

/-- A morphism from a quasi-affine scheme to an affine scheme is quasi-affine. See also [EGA, II
5.1.1]. -/
theorem isQuasiAffineHom_of_isQuasiAffine {W Z : Scheme.{u}} (p : W ⟶ Z)
    (hW : Scheme.IsQuasiAffine W) (hZ : IsAffine Z) : IsQuasiAffineHom p := by
  have := hW
  have := hZ
  have hqc : QuasiCompact p := quasiCompact_of_compactSpace p
  refine ⟨fun U hU ↦ ?_⟩
  have : CompactSpace (p ⁻¹ᵁ U).toScheme :=
    isCompact_iff_compactSpace.mp ((quasiCompact_iff_forall_isAffineOpen.mp hqc) U hU)
  exact Scheme.IsQuasiAffine.of_isImmersion (p ⁻¹ᵁ U).ι

namespace Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An object isomorphic to a fibre product is a fibre product. -/
theorem isPullback_of_iso_pullback {C : Type*} [Category C] {P X Y Z : C}
    (f : X ⟶ Z) (g : Y ⟶ Z) [HasPullback f g] (e : P ≅ pullback f g) :
    IsPullback (e.hom ≫ pullback.fst f g) (e.hom ≫ pullback.snd f g) f g :=
  IsPullback.of_iso_pullback ⟨by simp [pullback.condition]⟩ e rfl rfl

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Quasi-affine morphisms of algebraic spaces are stable under base change. -/
@[stacks 03WO]
theorem IsQuasiAffineHom.of_isPullback {X' Y' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : X ⟶ Y} {g : Y' ⟶ Y} {k : X' ⟶ X} {f' : X' ⟶ Y'} (sq : IsPullback k f' f g)
    (hf : IsQuasiAffineHom B S hS f) : IsQuasiAffineHom B S hS f' := by
  intro Z h
  obtain ⟨W, hW, ⟨e⟩⟩ := hf Z (h ≫ g)
  exact ⟨W, hW, ⟨(IsPullback.of_right' (isPullback_of_iso_pullback (h ≫ g) f e).flip
    sq).flip.isoPullback⟩⟩

/-- **Stacks 03WM, (1) ⟹ (2).** A representable morphism of algebraic spaces whose represented base
changes are quasi-affine is quasi-affine. -/
theorem isQuasiAffineHom_of_presheaf {f : X ⟶ Y}
    (hf : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f) :
    IsQuasiAffineHom B S hS f := by
  intro Z g
  exact ⟨hf.rep.pullback g, Scheme.isQuasiAffine_of_isQuasiAffineHom _ (hf.property_snd g)
    Z.property, ⟨(hf.rep.isPullback g).flip.isoPullback⟩⟩

/-- **Stacks 03WM, (1) ⟹ (3).** If the represented base changes of `f` are quasi-affine, then the
base change of `f` to some surjective étale chart `V` of the target is an object of the site that is
quasi-affine over `V`. -/
theorem exists_etaleChart_isQuasiAffineHom_of_presheaf {f : X ⟶ Y}
    (hY : IsAlgebraicSpace B S hS Y)
    (hf : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f) :
    ∃ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ Y) (W : BigFppfOver B S hS)
        (e : yoneda.obj W ≅ pullback g f),
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) g ∧
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) g ∧
      _root_.AlgebraicGeometry.IsQuasiAffineHom
        ((BigFppfOver.toScheme B S hS).map
          (yoneda.preimage (e.hom ≫ pullback.fst g f))) := by
  obtain ⟨V, g, hsurj, hetale⟩ := hY.exists_atlas
  refine ⟨V, g, hf.rep.pullback g, (hf.rep.isPullback g).flip.isoPullback,
    hsurj, hetale, ?_⟩
  rw [IsPullback.isoPullback_hom_fst, Functor.preimage_map]
  exact hf.property_snd g

/-- **Stacks 03WM, (2) ⟹ (4).** A quasi-affine morphism of algebraic spaces is quasi-affine over the
members of some Zariski covering of its target. -/
theorem exists_isZariskiCover_isQuasiAffineHom {f : X ⟶ Y}
    (hY : IsAlgebraicSpace B S hS Y) (hf : IsQuasiAffineHom B S hS f) :
    ∃ (I : Type u) (U : I → Subfunctor Y), IsZariskiCover B S hS I U ∧
      ∀ i, IsQuasiAffineHom B S hS (pullback.fst (U i).ι f) :=
  ⟨PUnit.{u + 1}, fun _ ↦ ⊤, isZariskiCover_top hY,
    fun _ ↦ IsQuasiAffineHom.of_isPullback
      (IsPullback.of_hasPullback (⊤ : Subfunctor Y).ι f).flip hf⟩

end Space

end AlgebraicGeometry

end
