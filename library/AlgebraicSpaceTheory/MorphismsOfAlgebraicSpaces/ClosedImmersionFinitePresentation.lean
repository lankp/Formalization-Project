/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/ClosedImmersionFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.QuasiSeparatedDiagonal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.KernelIdealAffineChartFiniteType
public import SchemeTheory.PropertiesOfSchemes.CharacterizingModulesFinite.Basic

/-!
# Closed immersions of algebraic spaces of finite presentation

A closed immersion `i : Z ⟶ X` of algebraic spaces is of finite presentation if and only if its
ideal sheaf is of finite type.

## Main results

* `AlgebraicGeometry.Space.isQuasiSeparated_of_isClosedImmersion`: a closed immersion is
  quasi-separated.
* `AlgebraicGeometry.Space.isFinitePresentation_iff_fg_ker_of_surjectiveEtaleChart`: `i` is of
  finite presentation if and only if its ideal on one surjective étale chart is finitely generated
  on every affine open.
* `AlgebraicGeometry.Space.isLocallyOfFinitePresentation_of_forall_affine_chart`: `i` is locally of
  finite presentation if its base changes to the affine étale charts are.
* `AlgebraicGeometry.Space.isFinitePresentation_iff_isFiniteTypeOnSite_kernelIdealSheaf`: the
  statement above.

## References

* [Stacks Project, Tag 084Q](https://stacks.math.columbia.edu/tag/084Q)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A closed immersion of algebraic spaces over `S` is quasi-separated. -/
theorem isQuasiSeparated_of_isClosedImmersion {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G}
    (hf : IsClosedImmersion B S hS f) : IsQuasiSeparated B S hS f :=
  isQuasiSeparated_of_mono B S hS f (mono_of_isClosedImmersion B S hS f hf)

variable {X Z : AlgebraicSpaces B S hS}

/-- A closed immersion is of finite presentation if and only if it is locally of finite
presentation. -/
theorem isFinitePresentation_iff_isLocallyOfFinitePresentation (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) :
    IsFinitePresentation B S hS i.hom ↔ IsLocallyOfFinitePresentation B S hS i.hom :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, isQuasiCompact_of_isClosedImmersion' B S hS hi,
    isQuasiSeparated_of_isClosedImmersion B S hS hi⟩⟩

/-- A closed immersion is locally of finite presentation if its base change to one surjective étale
chart is. -/
private theorem isLocallyOfFinitePresentation_of_surjectiveEtaleChart (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) {V : BigFppfOver B S hS} {b : yoneda.obj V ⟶ X.1}
    (hbEtale : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (hbSurj : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (h : _root_.AlgebraicGeometry.LocallyOfFinitePresentation
      ((BigFppfOver.toScheme B S hS).map (hi.rep.snd b))) :
    IsLocallyOfFinitePresentation B S hS i.hom :=
  (holdsOnEveryEtaleChart_iff_surjectiveChart B S hS
    (@_root_.AlgebraicGeometry.LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
    _root_.AlgebraicGeometry.LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget
    Z.2 X.2 i.hom).mpr
    ⟨_, V, hi.rep.fst b, b, hi.rep.snd b,
      (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback
        (hi.rep.isPullback b).flip hbEtale, hbEtale,
      (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback
        (hi.rep.isPullback b).flip hbSurj, ((hi.rep.isPullback b).w).symm, h⟩

/-- Let `i : Z ⟶ X` be a closed immersion of finite presentation and `V` an étale chart of `X`. The
ideal of `Z ×_X V` in `V` is finitely generated on every affine open. -/
theorem fg_ideal_ker_rep_snd_of_isFinitePresentation (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (h : IsFinitePresentation B S hS i.hom)
    {V : BigFppfOver B S hS} {b : yoneda.obj V ⟶ X.1}
    (hbEtale : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (A : ((BigFppfOver.toScheme B S hS).obj V).affineOpens) :
    (((BigFppfOver.toScheme B S hS).map (hi.rep.snd b)).ker.ideal A).FG := by
  have ha : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (hi.rep.fst b) :=
    (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback
      (hi.rep.isPullback b).flip hbEtale
  have hcomm : yoneda.map (hi.rep.snd b) ≫ b = hi.rep.fst b ≫ i.hom :=
    ((hi.rep.isPullback b).w).symm
  have hclosed : _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (hi.rep.snd b)) := hi.property_snd b
  exact (_root_.AlgebraicGeometry.locallyOfFinitePresentation_iff_fg_ker
    ((BigFppfOver.toScheme B S hS).map (hi.rep.snd b))).1
    (h.1 _ V (hi.rep.fst b) b (hi.rep.snd b) ha hbEtale hcomm) A

/-- **Stacks 084Q, on a chart.** Let `V` be a surjective étale chart of `X`. A closed immersion `i :
Z ⟶ X` is of finite presentation if and only if the ideal of `Z ×_X V` in `V` is finitely generated
on every affine open. See also [EGA, IV 1.4.5], [EGA, IV 8.6.1], [SGA, 3 XI 6.4]. -/
theorem isFinitePresentation_iff_fg_ker_of_surjectiveEtaleChart (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) {V : BigFppfOver B S hS} {b : yoneda.obj V ⟶ X.1}
    (hbEtale : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (hbSurj : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b) :
    IsFinitePresentation B S hS i.hom ↔
      ∀ A : ((BigFppfOver.toScheme B S hS).obj V).affineOpens,
        (((BigFppfOver.toScheme B S hS).map (hi.rep.snd b)).ker.ideal A).FG := by
  have hclosed : _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (hi.rep.snd b)) := hi.property_snd b
  refine ⟨fun h ↦ fg_ideal_ker_rep_snd_of_isFinitePresentation B S hS i hi h hbEtale, fun h ↦ ?_⟩
  rw [isFinitePresentation_iff_isLocallyOfFinitePresentation B S hS i hi]
  exact isLocallyOfFinitePresentation_of_surjectiveEtaleChart B S hS i hi hbEtale hbSurj
    ((_root_.AlgebraicGeometry.locallyOfFinitePresentation_iff_fg_ker _).2 h)

/-- If the base change of a closed immersion to the open subscheme `A` of `V` is locally of finite
presentation, then so is the restriction to `A` of its base change to `V`. -/
private theorem locallyOfFinitePresentation_morphismRestrict_snd (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) {V : BigFppfOver B S hS} (b : yoneda.obj V ⟶ X.1)
    (A : ((BigFppfOver.toScheme B S hS).obj V).Opens)
    (h : _root_.AlgebraicGeometry.LocallyOfFinitePresentation
      ((BigFppfOver.toScheme B S hS).map (hi.rep.snd (yoneda.map (openSubHom V A) ≫ b)))) :
    _root_.AlgebraicGeometry.LocallyOfFinitePresentation
      ((BigFppfOver.toScheme B S hS).map (hi.rep.snd b) ∣_ A) := by
  have : MorphismProperty.RespectsIso
      (@_root_.AlgebraicGeometry.LocallyOfFinitePresentation.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  obtain ⟨l, hsq⟩ := exists_isPullback_snd_comp B S hS hi.rep b (openSubHom V A) _ rfl
  rw [toScheme_map_openSubHom B S hS V A] at hsq
  rw [← hsq.isoIsPullback_hom_snd _ _
    (_root_.AlgebraicGeometry.isPullback_morphismRestrict
      ((BigFppfOver.toScheme B S hS).map (hi.rep.snd b)) A).flip] at h
  exact (MorphismProperty.cancel_left_of_respectsIso
    (@_root_.AlgebraicGeometry.LocallyOfFinitePresentation.{u}) _ _).1 h

/-- A closed immersion `i : Z ⟶ X` is locally of finite presentation if `Z ×_X C ⟶ C` is locally of
finite presentation for every affine étale chart `C` of `X`. -/
theorem isLocallyOfFinitePresentation_of_forall_affine_chart (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom)
    (hchartLFP : ∀ C : SmallEtale B S hS X.1,
      IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj C) →
        _root_.AlgebraicGeometry.LocallyOfFinitePresentation
          ((BigFppfOver.toScheme B S hS).map (hi.rep.snd C.1.hom))) :
    IsLocallyOfFinitePresentation B S hS i.hom := by
  obtain ⟨V, b, hbSurj, hbEtale⟩ := X.2.exists_atlas
  have hbchart : IsEtaleChart B S hS X.1 (CostructuredArrow.mk b) := hbEtale
  have hzl : _root_.AlgebraicGeometry.IsZariskiLocalAtTarget
      (@_root_.AlgebraicGeometry.LocallyOfFinitePresentation.{u}) :=
    _root_.AlgebraicGeometry.HasRingHomProperty.instIsZariskiLocalAtTarget
      (P := @_root_.AlgebraicGeometry.LocallyOfFinitePresentation.{u})
      (Q := RingHom.FinitePresentation)
  have hb : _root_.AlgebraicGeometry.LocallyOfFinitePresentation
      ((BigFppfOver.toScheme B S hS).map (hi.rep.snd b)) :=
    _root_.AlgebraicGeometry.IsZariskiLocalAtTarget.of_iSup_eq_top
      (fun A : ((BigFppfOver.toScheme B S hS).obj V).affineOpens ↦ A.1)
      (iSup_affineOpens_eq_top _) fun A ↦
        locallyOfFinitePresentation_morphismRestrict_snd B S hS i hi b A.1
          (hchartLFP (openChart B S hS X.1 ⟨CostructuredArrow.mk b, hbchart⟩ A.1) A.2)
  exact isLocallyOfFinitePresentation_of_surjectiveEtaleChart B S hS i hi hbEtale hbSurj hb

/-- **Stacks 084Q.** A closed immersion `i : Z ⟶ X` of algebraic spaces over `S` is of finite
presentation if and only if its ideal sheaf `Ker(𝒪_X ⟶ i_*𝒪_Z)` is of finite type on the small étale
site of `X`. See also [EGA, IV 1.4.5], [EGA, IV 8.6.1], [SGA, 3 XI 6.4]. -/
@[stacks 084Q]
theorem isFinitePresentation_iff_isFiniteTypeOnSite_kernelIdealSheaf (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) :
    IsFinitePresentation B S hS i.hom ↔
      SheafOfModules.IsFiniteTypeOnSite (kernelIdealSheaf B S hS i).toSheafOfModules := by
  refine ⟨isFiniteTypeOnSite_kernelIdealSheaf_of_isFinitePresentation B S hS i hi, fun hft ↦ ?_⟩
  refine (isFinitePresentation_iff_isLocallyOfFinitePresentation B S hS i hi).2 ?_
  refine isLocallyOfFinitePresentation_of_forall_affine_chart B S hS i hi fun C hCaff ↦ ?_
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj C.1.left) := hCaff
  have hclosed : _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (hi.rep.snd C.1.hom)) := hi.property_snd C.1.hom
  refine (_root_.AlgebraicGeometry.locallyOfFinitePresentation_iff_fg_ker _).2 ?_
  refine _root_.AlgebraicGeometry.Scheme.IdealSheafData.isFiniteType_of_fg_ideal_top _ ?_
  rw [Scheme.Hom.ker_apply]
  exact (isFiniteTypeOnSite_kernelIdealSheaf_iff_forall_affine_fg_ker B S hS i
    (isQuasiCompact_of_isClosedImmersion' B S hS hi) hi.rep).1 hft C hCaff

end AlgebraicGeometry.Space

end
