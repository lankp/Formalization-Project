/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.BlowupBaseChange.CartierTwistedInverseImage
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProjectiveSpaceCoefficient.ComparisonIso
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Defs
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Shift
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekStructureSheafCharts

/-!
# The twisted inverse image of a shifted module

The twisted inverse image `f^!` of a module placed in one degree, for an isomorphism, for the
inclusion of an effective Cartier divisor and for a projective space over an affine scheme.

## Main results

* `DCAG.Duality.nonempty_properShriek_obj_iso_of_isIso`: $e^!(F[a]) \cong (e^*F)[a]$ for an
  isomorphism `e`.
* `DCAG.Duality.nonempty_properShriek_subschemeι_obj_iso`: for an effective Cartier divisor
  $i \colon D \to W$ and an invertible `G`,
  $i^!(G[a]) \cong (i^*\mathcal{O}_W(D) \otimes i^*G)[a - 1]$.
* `DCAG.Duality.nonempty_properShriek_projToSpecCoeff_obj_iso`: for the projection `p` of
  $\mathbb{P}^n_R$, $p^!(\mathcal{O}[a]) \cong \mathcal{O}(-n - 1)[n + a]$.

## References

* [Stacks Project, Tag 0AA4](https://stacks.math.columbia.edu/tag/0AA4)
* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
-/

public section

open AlgebraicGeometry CategoryTheory

open DCAG.AlgebraicGeometry.ProjPolyChart DCAG.AlgebraicGeometry.TopDegreeBaseChange

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace DCAG.Duality

variable {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y]
  [QuasiSeparatedSpace Y]

/-- The twisted inverse image along an isomorphism `e` is the pullback: it takes $F[a]$ to
$(e^*F)[a]$. -/
theorem nonempty_properShriek_obj_iso_of_isIso (e : X ⟶ Y) [IsIso e] {F : Y.Modules} {a : ℤ}
    {K : quasiCoherentDerivedCategory Y}
    (eK : K.obj ≅ ((DerivedCategory.singleFunctor Y.Modules 0).obj F)⟦a⟧) :
    Nonempty (((properShriek e).obj K).obj ≅
      ((DerivedCategory.singleFunctor X.Modules 0).obj
        ((Scheme.Modules.pullback e).obj F))⟦a⟧) := by
  let r := Scheme.Modules.restrictFunctor e
  exact ⟨(ObjectProperty.ι _).mapIso ((twistedInverseImageIsoRestrictOfIsIso e).app K) ≪≫
    r.mapDerivedCategory.mapIso eK ≪≫ (r.mapDerivedCategory.commShiftIso a).app _ ≪≫
    (shiftFunctor _ a).mapIso ((r.mapDerivedCategorySingleFunctor 0).app F ≪≫
      (DerivedCategory.singleFunctor X.Modules 0).mapIso
        ((Scheme.Modules.restrictFunctorIsoPullback e).app F))⟩

/-- **The adjunction formula for an effective Cartier divisor** $i \colon D \to W$ and an invertible
sheaf `G`: $i^!(G[a])$ is $i^*\mathcal{O}_W(D) \otimes i^*G$, placed in degree $1 - a$.  For $a = 0$
and $\mathbf{R}\mathcal{H}om(\mathcal{O}_D, -)$ in place of $i^!$ this is AxiomMath's
`DCAG.Duality.nonempty_derivedSheafHomExactSupport_single_iso` ([Stacks, Tag 0AA4]). -/
theorem nonempty_properShriek_subschemeι_obj_iso {W : Scheme.{u}} [IsLocallyNoetherian W]
    [CompactSpace W] [QuasiSeparatedSpace W] (D : W.IdealSheafData)
    [DCAG.Divisors.IsEffectiveCartierDivisor D] [CompactSpace D.subscheme]
    [QuasiSeparatedSpace D.subscheme] (G : W.Modules) [DCAG.Ample.IsInvertibleModule W G] {a : ℤ}
    {K : quasiCoherentDerivedCategory W}
    (eK : K.obj ≅ ((DerivedCategory.singleFunctor W.Modules 0).obj G)⟦a⟧) :
    Nonempty (((properShriek D.subschemeι).obj K).obj ≅
      ((DerivedCategory.singleFunctor D.subscheme.Modules 1).obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor
            (DCAG.SheafOfModules.ringedSite D.subscheme.sheaf).O).obj
          ((Scheme.Modules.pullback D.subschemeι).obj (DCAG.Divisors.divisorSheaf D))).obj
        ((Scheme.Modules.pullback D.subschemeι).obj G)))⟦a⟧) := by
  obtain ⟨e₁⟩ := LocallySmall.isDerivedSheafHomRightAdjoint_of_pseudoCoherent D.subschemeι
    ((pseudoCoherent_iff_locallyOfFiniteType _).2 inferInstance)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs D.subschemeι) _
    (twistedInverseImageAdjunction D.subschemeι
      (isQuasicoherent_homology_derivedPushforward_of_qcqs D.subschemeι))
  obtain ⟨e₂⟩ := nonempty_derivedSheafHomExactSupport_single_iso D G
  have hK : DerivedCategoryB.IsBoundedBelow K.obj :=
    ⟨-a, fun m hm ↦ (DerivedCategory.isZero_of_isGE _ (-a) m hm).of_iso
      ((DerivedCategory.homologyFunctor _ m).mapIso (eK ≪≫
        ((DerivedCategory.singleFunctors W.Modules).shiftIso a (-a) 0 (by ring)).app G))⟩
  let := (LocallySmall.derivedModulePushforwardSheafHomExactSupportAdjunction
    D.subschemeι).rightAdjointCommShift ℤ
  exact ⟨e₁.app ⟨K, hK⟩ ≪≫ (LocallySmall.derivedSheafHomExactSupport D.subschemeι).mapIso eK ≪≫
    ((LocallySmall.derivedSheafHomExactSupport D.subschemeι).commShiftIso a).app _ ≪≫
    (shiftFunctor _ a).mapIso e₂⟩

/-- **The twisted inverse image along** $p \colon \mathbb{P}^n_R \to \operatorname{Spec} R$ of the
structure sheaf placed in one degree: $p^!(\mathcal{O}[a]) \cong \mathcal{O}(-n - 1)[n + a]$.
This is AxiomMath's `DCAG.Duality.ProjCoeff.twistedInverseImageIso`, up to the shift. -/
theorem nonempty_properShriek_projToSpecCoeff_obj_iso (R : Type u) [CommRing R] (n : ℕ) {a : ℤ}
    {K : quasiCoherentDerivedCategory (Spec (CommRingCat.of R))}
    (eK : K.obj ≅ ((DerivedCategory.singleFunctor (Spec (CommRingCat.of R)).Modules 0).obj
      (SheafOfModules.unit (Spec (CommRingCat.of R)).ringCatSheaf))⟦a⟧) :
    Nonempty (((properShriek (projToSpecCoeff R n)).obj K).obj ≅
      ((DerivedCategory.singleFunctor (ProjCoeff.P R n).Modules 0).obj
        (ProjCoeff.O R n (-n - 1)))⟦n + a⟧) := by
  let M := ProjCoeff.Mqc R (ModuleCat.of R R)
  let eM : M.obj ≅ (DerivedCategory.singleFunctor (Spec (CommRingCat.of R)).Modules 0).obj
      (SheafOfModules.unit (Spec (CommRingCat.of R)).ringCatSheaf) :=
    (AlgebraicGeometry.derivedTildeCompι (.of R)).app _ ≪≫
      ((tilde.functor (.of R)).mapDerivedCategorySingleFunctor 0).app _ ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso (tildeFactorObjSelfIso R)
  let e₁ : K ≅ M⟦a⟧ := (ObjectProperty.fullyFaithfulι _).preimageIso
    (eK ≪≫ (shiftFunctor _ a).mapIso eM.symm ≪≫ (((ObjectProperty.ι _).commShiftIso a).app M).symm)
  obtain ⟨e₂, -⟩ := exists_iso_properShriek_shift (projToSpecCoeff R n) M a
  let e₃ : (properShriek (projToSpecCoeff R n)).obj M ≅ ProjCoeff.Gqc R n (ModuleCat.of R R) :=
    ((twistedInverseImageAdjunction (projToSpecCoeff R n)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).rightAdjointUniq
        (ProjCoeff.adjq R n)).app M ≪≫ ProjCoeff.twistedInverseImageIso R n _
  exact ⟨(ObjectProperty.ι _).mapIso ((properShriek _).mapIso e₁ ≪≫ e₂.symm ≪≫
      (shiftFunctor _ a).mapIso e₃) ≪≫ ((ObjectProperty.ι _).commShiftIso a).app _ ≪≫
    ((shiftFunctorAdd _ (n : ℤ) a).app _).symm ≪≫
    (shiftFunctor _ ((n : ℤ) + a)).mapIso ((DerivedCategory.singleFunctor _ 0).mapIso
      (geometricFactorFormulaObjSelfIso R (ProjCoeff.W R n) (ProjCoeff.O R n (-n - 1))))⟩

end DCAG.Duality
