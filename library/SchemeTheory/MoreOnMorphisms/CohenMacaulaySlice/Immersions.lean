/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/CohenMacaulaySlice/Immersions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.ClosedImmersion.RingedSpaceComorphism
public import SchemeTheory.Divisors.ClosedComposition
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import SchemeTheory.MoreOnMorphisms.CohenMacaulaySlice.FiberSequence

/-!
# Restriction and base change of the closed subscheme of an ideal sheaf

## Main results

* `DCAG.AlgebraicGeometry.isRegularImmersion_comap_of_isOpenImmersion`,
  `DCAG.AlgebraicGeometry.flat_comap_of_isOpenImmersion`: the pullback along an open immersion of a
  closed subscheme that is regularly immersed, or flat over a base, has the same property.
* `DCAG.AlgebraicGeometry.isRegularImmersion_pullback_snd_of_isRelativeQuasiRegular`: the base
  change of a relative quasi-regular immersion is a regular immersion.

## References

* [Stacks Project, Lemma 37.23.2 (Tag 06LI)](https://stacks.math.columbia.edu/tag/06LI)
* [Stacks Project, Lemma 31.22.4 (Tag 067P)](https://stacks.math.columbia.edu/tag/067P)
* [Stacks Project, Lemma 31.23.4 (Tag 063U)](https://stacks.math.columbia.edu/tag/063U)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry

open DCAG.AlgebraicGeometry.RegularIdealSheaf

namespace DCAG.AlgebraicGeometry

universe u

variable {X Y S : Scheme.{u}}

/-- The closed subscheme of the pullback of an ideal sheaf along `j` is the pullback along `j` of
its closed subscheme. -/
theorem isPullback_subschemeι_comap (I : X.IdealSheafData) (j : Y ⟶ X) :
    IsPullback (I.comap j).subschemeι ((I.comapIso j).hom ≫ pullback.snd j I.subschemeι) j
      I.subschemeι :=
  (IsPullback.of_hasPullback j I.subschemeι).of_iso' (I.comapIso j) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

/-- If the closed subscheme of `I` is a regular immersion, so is the closed subscheme of the
pullback of `I` along an open immersion. -/
theorem isRegularImmersion_comap_of_isOpenImmersion (I : X.IdealSheafData) (j : Y ⟶ X)
    [IsOpenImmersion j] (hI : IsRegularImmersion I.subschemeι) :
    IsRegularImmersion (I.comap j).subschemeι :=
  isRegularImmersion_of_isPullback_of_flat (isPullback_subschemeι_comap I j) hI

/-- If the closed subscheme of `I` is flat over `S`, so is the closed subscheme of the pullback of
`I` along an open immersion. -/
theorem flat_comap_of_isOpenImmersion (I : X.IdealSheafData) (f : X ⟶ S) (j : Y ⟶ X)
    [IsOpenImmersion j] [Flat (I.subschemeι ≫ f)] : Flat ((I.comap j).subschemeι ≫ j ≫ f) := by
  have he : (I.comap j).subschemeι ≫ j ≫ f =
      (I.comapIso j).hom ≫ pullback.snd j I.subschemeι ≫ (I.subschemeι ≫ f) := by
    simp [← Category.assoc]
  rw [he]
  infer_instance

/-- The base change of a relative quasi-regular immersion is a regular immersion. -/
theorem isRegularImmersion_pullback_snd_of_isRelativeQuasiRegular {Z S' : Scheme.{u}}
    (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f] (i : Z ⟶ X) [IsImmersion i]
    (hi : IsRelativeQuasiRegularImmersion f i) (g : S' ⟶ S) :
    IsRegularImmersion (pullback.snd i (pullback.fst f g)) := by
  let j := pullback.fst (pullback.snd g f) i
  let b : pullback i (pullback.fst f g) ⟶ pullback (pullback.snd g f) i :=
    pullback.lift (pullback.snd i (pullback.fst f g) ≫ (pullbackSymmetry f g).hom)
      (pullback.fst i (pullback.fst f g)) (by simp [pullback.condition])
  have hbsnd : b ≫ pullback.snd (pullback.snd g f) i = pullback.fst i (pullback.fst f g) :=
    pullback.lift_snd _ _ _
  have houter : IsPullback (b ≫ pullback.snd (pullback.snd g f) i)
      (pullback.snd i (pullback.fst f g)) i ((pullbackSymmetry f g).hom ≫ pullback.snd g f) := by
    rw [hbsnd, pullbackSymmetry_hom_comp_snd]
    exact IsPullback.of_hasPullback i (pullback.fst f g)
  have hsq : IsPullback (pullback.snd i (pullback.fst f g)) b (pullbackSymmetry f g).hom j :=
    (houter.of_right (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback (pullback.snd g f) i).flip).flip
  exact isRegularImmersion_of_isPullback_of_flat hsq
    (isRegularImmersion_baseChange_of_isRelativeQuasiRegularImmersion f i hi g)

/-- If the image in `𝒪_{Y, j z}` of an element of `𝒪_{X, i (j z)}` is the germ of a global section
`a`, then its image in `𝒪_{Z, z}` is the germ of the pullback of `a`. -/
private theorem germ_comp_of_lift {Z : Scheme.{u}} (i : Y ⟶ X) (j : Z ⟶ Y) (z : Z)
    (h : X.presheaf.stalk (i (j z))) (a : Γ(Y, ⊤))
    (ha : (i.stalkMap (j z)).hom h = Y.presheaf.germ ⊤ (j z) trivial a) :
    ((j ≫ i).stalkMap z).hom h = Z.presheaf.germ ⊤ z trivial (j.appTop a) := by
  rw [Scheme.Hom.stalkMap_comp]
  exact (congrArg (j.stalkMap z).hom ha).trans congr($(appTop_comp_germ_top j z) a).symm

/-- Let `j : Z ⟶ Y` and `i : Y ⟶ X` map `z` to `y` and `y` to `x`. If the image in `𝒪_{Y, y}` of an
element of `𝒪_{X, x}` is the germ of a global section `a`, then its image in `𝒪_{Z, z}` is the germ
of the pullback of `a`. -/
theorem germ_comp_of_lift_of_eq {Z : Scheme.{u}} (i : Y ⟶ X) (j : Z ⟶ Y) (q : Z ⟶ X)
    (hq : j ≫ i = q) (z : Z) {y : Y} (hy : j z = y) {x : X} (hx : i y = x)
    (h : X.presheaf.stalk x) (a : Γ(Y, ⊤))
    (ha : (i.stalkMap y).hom (hx.symm ▸ h) = Y.presheaf.germ ⊤ y trivial a) :
    (q.stalkMap z).hom ((show q z = x by rw [← hq]; exact (congrArg i hy).trans hx).symm ▸ h) =
      Z.presheaf.germ ⊤ z trivial (j.appTop a) := by
  subst hq hy hx
  exact germ_comp_of_lift i j z h a ha

end DCAG.AlgebraicGeometry
