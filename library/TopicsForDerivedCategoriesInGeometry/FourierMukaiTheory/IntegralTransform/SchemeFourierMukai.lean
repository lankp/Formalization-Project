/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.SchemeFibreProduct
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedFourierMukai
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.QuasiCoherent
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.Generation
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.SchemeTransform
public import TriangulatedCategories.Basic

/-!
# Fourier–Mukai functors of schemes as integral transforms of algebraic spaces

Let `T₁`, `T₂` be Noetherian schemes over a scheme `P`, with `T₁ ⟶ P` quasi-compact and
quasi-separated, and let `K ∈ D_qc(T₁ ×_P T₂)`. The Fourier–Mukai functor
`Φ_K = Rp₂_*(Lp₁^*(-) ⊗^L K)`, formed on the Zariski sites, restricts to an equivalence
`D^b_coh(T₁) ⥤ D^b_coh(T₂)` if and only if the integral transform of the represented algebraic
spaces, formed on the small étale sites with the corresponding kernel, restricts to an equivalence
`D^b_coh(h_{T₁}) ⥤ D^b_coh(h_{T₂})`.

## Main definitions

* `DCAG.IntegralTransform.schemeKernel`: the kernel on `h_{T₁} ×_{h_P} h_{T₂}` corresponding
  to `K`.

## Main results

* `DCAG.IntegralTransform.dbCoh_schemeKernel_iff`: it is in `D^b_coh` if and only if `K` is.
* `DCAG.IntegralTransform.isEquivalenceOn_transformOver_schemeKernel_iff`: the comparison of
  the two integral transforms on `D^b_coh`.

## References

* [Stacks Project, Tag 0FYQ](https://stacks.math.columbia.edu/tag/0FYQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver
open DCAG.CategoricalPreliminaries DCAG.Equivalence DCAG.Openness

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace

universe u

/-! ### Equivalences on subcategories along a square -/

/-- Let `G₁`, `G₂` restrict to equivalences `P ⥤ P'` and `Q ⥤ Q'`, and let `F ⋙ G₂ ≅ G₁ ⋙ F'` on
`P`. If `G₂` reflects membership in `Q'` on the image of `P` under `F`, then `F` restricts to an
equivalence `P ⥤ Q` if and only if `F'` restricts to an equivalence `P' ⥤ Q'`. -/
theorem isEquivalenceOn_iff_of_square {C D C' D' : Type*} [Category* C] [Category* D]
    [Category* C'] [Category* D'] {P : ObjectProperty C} {Q : ObjectProperty D}
    {P' : ObjectProperty C'} {Q' : ObjectProperty D'} [Q'.IsClosedUnderIsomorphisms]
    {G₁ : C ⥤ C'} {G₂ : D ⥤ D'} (h₁ : IsEquivalenceOn P P' G₁) (h₂ : IsEquivalenceOn Q Q' G₂)
    {F : C ⥤ D} {F' : C' ⥤ D'} (e : P.ι ⋙ F ⋙ G₂ ≅ P.ι ⋙ G₁ ⋙ F')
    (hQ : ∀ X, P X → Q' (G₂.obj (F.obj X)) → Q (F.obj X)) :
    IsEquivalenceOn P Q F ↔ IsEquivalenceOn P' Q' F' := by
  have hes := (isEquivalenceOn_iff.1 h₁).2
  obtain ⟨m₁, _⟩ := isEquivalenceOn_iff_exists.1 h₁
  obtain ⟨m₂, _⟩ := isEquivalenceOn_iff_exists.1 h₂
  have hF : (∀ X, P X → Q (F.obj X)) ↔ ∀ X', P' X' → Q' (F'.obj X') := by
    refine ⟨fun h X' hX' ↦ ?_, fun h X hX ↦
      hQ X hX (Q'.prop_of_iso (e.app ⟨X, hX⟩).symm (h _ (m₁ X hX)))⟩
    obtain ⟨X, hX, ⟨i⟩⟩ := hes X' hX'
    exact Q'.prop_of_iso (e.app ⟨X, hX⟩ ≪≫ F'.mapIso i.symm) (m₂ _ (h X hX))
  let i (h : ∀ X, P X → Q (F.obj X)) (h' : ∀ X', P' X' → Q' (F'.obj X')) :
      Q.lift (P.ι ⋙ F) (fun X ↦ h X.obj X.property) ⋙
          Q'.lift (Q.ι ⋙ G₂) (fun X ↦ m₂ X.obj X.property) ≅
        P'.lift (P.ι ⋙ G₁) (fun X ↦ m₁ X.obj X.property) ⋙
          Q'.lift (P'.ι ⋙ F') (fun X ↦ h' X.obj X.property) :=
    (Q'.fullyFaithfulι.whiskeringRight _).preimageIso e
  rw [isEquivalenceOn_iff_exists, isEquivalenceOn_iff_exists]
  refine ⟨fun ⟨h, _⟩ ↦ ⟨hF.1 h, ?_⟩, fun ⟨h', _⟩ ↦ ⟨hF.2 h', ?_⟩⟩
  · have := Functor.isEquivalence_of_iso (i h (hF.1 h))
    exact Functor.isEquivalence_of_comp_left
      (P'.lift (P.ι ⋙ G₁) (fun X ↦ m₁ X.obj X.property)) _
  · have := Functor.isEquivalence_of_iso (i (hF.2 h') h').symm
    exact Functor.isEquivalence_of_comp_right _
      (Q'.lift (Q.ι ⋙ G₂) (fun X ↦ m₂ X.obj X.property))

/-! ### The comparison -/

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {T₁ T₂ P : BigFppfOver B S hS}
  (f : T₁ ⟶ P) (g : T₂ ⟶ P)

/-- The identification `h_{T₁ ×_P T₂} ≅ h_{T₁} ×_{h_P} h_{T₂}`. -/
def schemeSpaceFibreProductIso :
    schemeSpace (BigFppfOver.fibreProduct f g) ≅ pullback (schemeSpaceMap f) (schemeSpaceMap g) :=
  (isPullback_schemeSpaceMap_fibreProduct f g).isoPullback

/-- The comparison of the two fibre products is the one given by
`isPullback_schemeSpaceMap_fibreProduct`. -/
theorem schemeSpaceFibreProductIso_eq : schemeSpaceFibreProductIso f g =
    (isPullback_schemeSpaceMap_fibreProduct f g).isoPullback :=
  rfl

/-- The kernel on `h_{T₁} ×_{h_P} h_{T₂}` corresponding to `K ∈ D(T₁ ×_P T₂)`: the complex `ε^*K` on
the space represented by `T₁ ×_P T₂`, transported along `schemeSpaceFibreProductIso`. -/
def schemeKernel (K : DerivedCategory
    (pullback ((toScheme B S hS).map f) ((toScheme B S hS).map g)).Modules) :
    D B S hS (pullback (schemeSpaceMap f) (schemeSpaceMap g)) :=
  (pull (schemeSpaceFibreProductIso f g).inv).obj
    ((schemeAssociated (BigFppfOver.fibreProduct f g)).obj K)

/-- The kernel corresponding to `K` is the pullback of `ε^*K` along the inverse of the
identification of the two fibre products. -/
theorem schemeKernel_eq (K : DerivedCategory
    (pullback ((toScheme B S hS).map f) ((toScheme B S hS).map g)).Modules) :
    schemeKernel f g K = (pull (schemeSpaceFibreProductIso f g).inv).obj
      ((schemeAssociated (BigFppfOver.fibreProduct f g)).obj K) :=
  rfl

/-- **The kernel corresponding to `K` is in `D^b_coh` if and only if `K` is**, for `T₁ ×_P T₂`
Noetherian and `K ∈ D_qc(T₁ ×_P T₂)`. -/
theorem dbCoh_schemeKernel_iff
    [hN : IsNoetherian (pullback ((toScheme B S hS).map f) ((toScheme B S hS).map g))]
    (K : DerivedCategory (pullback ((toScheme B S hS).map f) ((toScheme B S hS).map g)).Modules)
    (hK : DCAG.Duality.derivedQuasiCoherent
      (Limits.pullback ((toScheme B S hS).map f) ((toScheme B S hS).map g)) K) :
    DbCoh _ (schemeKernel f g K) ↔ boundedCoherentDerived _ K := by
  have : IsNoetherian ((toScheme B S hS).obj (BigFppfOver.fibreProduct f g)) := hN
  let e := schemeSpaceFibreProductIso f g
  refine Iff.trans ⟨fun h ↦ ?_, fun h ↦ dbCoh_pull_iso e.symm h⟩
    (dbCoh_schemeAssociated_obj_iff (BigFppfOver.fibreProduct f g) K hK)
  exact (DbCoh _).prop_of_iso (pullPullInvIso e _) (dbCoh_pull_iso e h)

/-- **The Fourier–Mukai functor of schemes with kernel `K` restricts to an equivalence on `D^b_coh`
if and only if the integral transform of the represented spaces does**: for Noetherian schemes
`T₁`, `T₂` over `P`, with `T₁ ⟶ P` quasi-compact and quasi-separated, and `K ∈ D_qc(T₁ ×_P T₂)`.
Here the functor of schemes is AxiomMath's `AlgebraicGeometry.fourierMukai` ([Stacks, Tag 0FYQ]),
formed on the Zariski sites. -/
theorem isEquivalenceOn_transformOver_schemeKernel_iff
    [IsNoetherian ((toScheme B S hS).obj T₁)] [IsNoetherian ((toScheme B S hS).obj T₂)]
    [QuasiCompact ((toScheme B S hS).map f)] [QuasiSeparated ((toScheme B S hS).map f)]
    (K : DerivedCategory (pullback ((toScheme B S hS).map f) ((toScheme B S hS).map g)).Modules)
    (hK : DCAG.Duality.derivedQuasiCoherent
      (Limits.pullback ((toScheme B S hS).map f) ((toScheme B S hS).map g)) K) :
    IsEquivalenceOn (DbCoh (schemeSpace T₁)) (DbCoh (schemeSpace T₂))
        (transformOver (schemeSpaceMap f) (schemeSpaceMap g) (schemeKernel f g K)) ↔
      IsEquivalenceOn (boundedCoherentDerived ((toScheme B S hS).obj T₁))
        (boundedCoherentDerived ((toScheme B S hS).obj T₂))
        (fourierMukai ((toScheme B S hS).map f) ((toScheme B S hS).map g) K) := by
  have : QuasiCompact ((toScheme B S hS).map (BigFppfOver.fibreProductSnd f g)) :=
    inferInstanceAs (QuasiCompact (pullback.snd ((toScheme B S hS).map f) _))
  have : QuasiSeparated ((toScheme B S hS).map (BigFppfOver.fibreProductSnd f g)) :=
    inferInstanceAs (QuasiSeparated (pullback.snd ((toScheme B S hS).map f) _))
  have hle := boundedCoherentDerived_le_isQuasicoherent ((toScheme B S hS).obj T₁)
  let e := schemeSpaceFibreProductIso f g
  let α : (boundedCoherentDerived ((toScheme B S hS).obj T₁)).ι ⋙
      fourierMukai ((toScheme B S hS).map f) ((toScheme B S hS).map g) K ⋙ schemeAssociated T₂ ≅
      (boundedCoherentDerived ((toScheme B S hS).obj T₁)).ι ⋙ schemeAssociated T₁ ⋙
        spanTransform (schemeSpaceMap (BigFppfOver.fibreProductFst f g))
          (schemeSpaceMap (BigFppfOver.fibreProductSnd f g))
          ((schemeAssociated (BigFppfOver.fibreProduct f g)).obj K) :=
    Functor.isoWhiskerLeft (ObjectProperty.ιOfLE hle) (representedDerivedAssociatedModuleSpanIso
      (BigFppfOver.fibreProductFst f g) (BigFppfOver.fibreProductSnd f g) K hK)
  refine (fFOrEquivOn_spanTransform_iff true (fun X ↦ DbCoh X) (fun _ ↦ inferInstance)
    (fun i _ hE ↦ dbCoh_pull_iso i hE) _ _ _ (schemeSpaceMap (BigFppfOver.fibreProductFst f g))
    (schemeSpaceMap (BigFppfOver.fibreProductSnd f g))
    ((schemeAssociated (BigFppfOver.fibreProduct f g)).obj K)
    (Iso.refl _) (Iso.refl _) e ?_ ?_ (pullPullInvIso e _).symm).symm.trans
    (isEquivalenceOn_iff_of_square (isEquivalenceOn_schemeAssociated T₁)
      (isEquivalenceOn_schemeAssociated T₂)
      α fun M hM ↦ (dbCoh_schemeAssociated_obj_iff T₂ _ (isQuasicoherent_homology_fourierMukai
        _ _ K hK M (hle M hM))).1).symm
  · rw [Iso.refl_hom, Category.comp_id]
    exact (IsPullback.isoPullback_hom_fst _).symm
  · rw [Iso.refl_hom, Category.comp_id]
    exact (IsPullback.isoPullback_hom_snd _).symm

end DCAG.IntegralTransform
