/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.Noetherian
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.ActionOfFamily
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SkyscraperPushforward

/-!
# The action of a group on a Fourier–Mukai partner

Let $Y_1$ and $Y_2$ be proper schemes over an algebraically closed field which are Fourier–Mukai
partners given by $E$. An action of a smooth connected group scheme on $Y_1$ induces one on $Y_2$ if
$Y_2$ is reduced.

## Main results

* `DCAG.FieldKernels.exists_modObj_translationTransform`: the action on $Y_2$.
* `DCAG.FieldKernels.nonempty_fourierMukai_translate_iso`: $\Phi_E$ is compatible with the
  two actions on the points whose transforms are shifts of points.

## Tags

Fourier–Mukai partner, group action
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Over
open DCAG.CompleteIntersection DCAG.IntegralTransform

universe u

namespace DCAG.FieldKernels

attribute [local instance 100000] HasDerivedCategory.standard

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
  (f₂ : Y₂ ⟶ Spec (.of k)) [IsProper f₁] [IsProper f₂]
  (E : DerivedCategory (pullback f₁ f₂).Modules)
  [AlgebraicGeometry.IsNoetherian Y₁] [AlgebraicGeometry.IsNoetherian Y₂]
  {G : Over (Spec (.of k))} [GrpObj G] [ModObj G (Over.mk f₁)]

/-- The functor $\Theta_\lambda$ commutes with shifts. -/
instance instCommShiftTranslationTransform (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    (translationTransform f₁ f₂ E l).CommShift ℤ :=
  inferInstanceAs ((fourierMukai f₂ f₁ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E)) ⋙
    derivedPushforwardModules (translateHom f₁ l) ⋙
      fourierMukai f₁ f₂ E).CommShift ℤ)

instance preservesZeroMorphisms_translationTransform (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    (translationTransform f₁ f₂ E l).PreservesZeroMorphisms :=
  inferInstanceAs ((fourierMukai f₂ f₁ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E)) ⋙
    derivedPushforwardModules (translateHom f₁ l) ⋙
      fourierMukai f₁ f₂ E).PreservesZeroMorphisms)

variable {f₁ f₂ E}

omit [AlgebraicGeometry.IsNoetherian Y₁] [AlgebraicGeometry.IsNoetherian Y₂] in
/-- $\Phi_{\mathbf{L}s^*E^r}(\Phi_E(M)) \cong M$ for a bounded complex $M$ with coherent
cohomology. -/
theorem nonempty_fourierMukai_comp_iso (hE : IsPartnerKernel f₁ f₂ E)
    {M : DerivedCategory Y₁.Modules} (hM : boundedCoherentDerived Y₁ M) :
    Nonempty ((fourierMukai f₂ f₁ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E))).obj
      ((fourierMukai f₁ f₂ E).obj M) ≅ M) := by
  obtain ⟨e, ⟨a⟩, ⟨b⟩⟩ := hE.exists_equivalence_boundedCoherentDerived
  exact ⟨(fourierMukai f₂ f₁ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E))).mapIso
      (a.app ⟨M, hM⟩).symm ≪≫ (b.app (e.functor.obj ⟨M, hM⟩)).symm ≪≫
    (boundedCoherentDerived Y₁).ι.mapIso (e.unitIso.app ⟨M, hM⟩).symm⟩

/-- If $\Phi_E(\mathcal{O}_y) \cong \mathcal{O}_{y'}[m]$ and
$\Theta_\lambda(\mathcal{O}_{y'}) \cong \mathcal{O}_{\lambda y'}$, then
$\Phi_E(\mathcal{O}_{\lambda y}) \cong \mathcal{O}_{\lambda y'}[m]$. -/
theorem nonempty_fourierMukai_translate_iso [IsAlgClosed k] (hE : IsPartnerKernel f₁ f₂ E)
    [ModObj G (Over.mk f₂)] (l : 𝟙_ (Over (Spec (.of k))) ⟶ G)
    (y : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk f₁) (y' : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk f₂)
    (h : Nonempty ((translationTransform f₁ f₂ E l).obj (skyscraperObj Y₂ (imagePoint y')) ≅
      skyscraperObj Y₂ (imagePoint (y' ≫ ModObj.translate (Over.mk f₂) l)))) {m : ℤ}
    (e : (fourierMukai f₁ f₂ E).obj (skyscraperObj Y₁ (imagePoint y)) ≅
      (skyscraperObj Y₂ (imagePoint y'))⟦m⟧) :
    Nonempty ((fourierMukai f₁ f₂ E).obj
        (skyscraperObj Y₁ (imagePoint (y ≫ ModObj.translate (Over.mk f₁) l))) ≅
      (skyscraperObj Y₂ (imagePoint (y' ≫ ModObj.translate (Over.mk f₂) l)))⟦m⟧) := by
  obtain ⟨h⟩ := h
  have h1 : LocallyOfFiniteType (Over.mk f₁).hom := inferInstanceAs (LocallyOfFiniteType f₁)
  have hy := isClosed_imagePoint (X := Over.mk f₁) y
  obtain ⟨a⟩ := nonempty_derivedPushforward_skyscraperObj_iso (X := Y₁) (Y := Y₁) f₁ f₁
    (ModObj.translate (Over.mk f₁) l).left (Over.w (ModObj.translate (Over.mk f₁) l)) hy
    (isClosed_imagePoint (y ≫ ModObj.translate (Over.mk f₁) l))
  obtain ⟨b⟩ := nonempty_fourierMukai_comp_iso hE
    (derivedCategoryBBounded_isCoherent_skyscraperObj (X := Y₁) _ hy)
  exact ⟨(fourierMukai f₁ f₂ E).mapIso
    (a.symm ≪≫ (derivedPushforward (translateHom f₁ l)).mapIso b.symm) ≪≫
    (translationTransform f₁ f₂ E l).mapIso e ≪≫
    ((translationTransform f₁ f₂ E l).commShiftIso m).app _ ≪≫ (shiftFunctor _ m).mapIso h⟩

variable (f₁ f₂ E) (G)
/-- **The action on a Fourier–Mukai partner.** Let $Y_1$ and $Y_2$ be proper schemes over an
algebraically closed field which are Fourier–Mukai partners given by $E$, with $Y_2$ reduced, and
let a smooth connected group scheme $G$ of finite type act on $Y_1$. Then $G$ acts on $Y_2$ with
$\Theta_\lambda(\mathcal{O}_y) \cong \mathcal{O}_{\lambda y}$ for all points $\lambda$ of $G$
and $y$ of $Y_2$. -/
theorem exists_modObj_translationTransform [IsAlgClosed k] [Smooth G.hom] [QuasiCompact G.hom]
    [ConnectedSpace G.left] [IsReduced Y₂] (hE : IsPartnerKernel f₁ f₂ E) :
    ∃ _ : ModObj G (Over.mk f₂),
      ∀ (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) (y : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk f₂),
        Nonempty ((translationTransform f₁ f₂ E l).obj (skyscraperObj Y₂ (imagePoint y)) ≅
          skyscraperObj Y₂ (imagePoint (y ≫ ModObj.translate (Over.mk f₂) l))) := by
  have := isNoetherian_of_locallyOfFiniteType (pullback.fst f₁ f₂)
  obtain ⟨A, hA, hAΘ⟩ := exists_iso_translationTransform_skyscraperObj f₁ f₂ E G hE
  have h1 : IsProper (Over.mk f₂).hom := inferInstanceAs (IsProper f₂)
  have h2 : AlgebraicGeometry.IsNoetherian (Over.mk f₂).left := inferInstanceAs (IsNoetherian Y₂)
  have h3 : IsReduced (Over.mk f₂).left := inferInstanceAs (IsReduced Y₂)
  have h4 : AlgebraicGeometry.IsNoetherian (pullback (G ⊗ Over.mk f₂).hom (Over.mk f₂).hom) := by
    have h5 : LocallyOfFiniteType (G ⊗ Over.mk f₂).hom :=
      inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst G.hom f₂ ≫ G.hom))
    have h6 : QuasiCompact (G ⊗ Over.mk f₂).hom :=
      inferInstanceAs (QuasiCompact (Limits.pullback.fst G.hom f₂ ≫ G.hom))
    exact Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k
      (pullback.snd (G ⊗ Over.mk f₂).hom f₂ ≫ f₂)
  exact exists_modObj_of_family (Y := Over.mk f₂) (translationTransform f₁ f₂ E)
    hE.isEquivalenceOn_translationTransform (hE.nonempty_translationTransform_one_iso G)
    hE.nonempty_translationTransform_mul_iso A hA hAΘ

end DCAG.FieldKernels
