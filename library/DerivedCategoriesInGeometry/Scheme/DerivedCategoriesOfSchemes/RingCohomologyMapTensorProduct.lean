/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/RingCohomologyMapTensorProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RingCohomologyMapTensor
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorMonoidalIso
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorKFlatLeft

/-!
# The comparison map on a derived tensor product

Let `R → A`, `R → R'`, `A → A'`, `R' → A'` be a commutative square of commutative rings, `M` in
`D(A)` and `φ : M ⊗ᴸ_A A' ⟶ N`.  If the composite `M ⊗ᴸ_R R' ⟶ M ⊗ᴸ_A A' ⟶ N` is an isomorphism,
then so is `(E ⊗ᴸ_A M) ⊗ᴸ_R R' ⟶ (E ⊗ᴸ_A M) ⊗ᴸ_A A' ⟶ (E ⊗ᴸ_A A') ⊗ᴸ_{A'} N` for every `E` in
`D(A)`.  This is the statement on rings in [Stacks, Tag 0DKI], part (1).

## Main definitions

* `RingTheory.TorIndependence.derivedProjectionIso`: the projection formula `E ⊗ᴸ_A N ≅ (E ⊗ᴸ_A A')
  ⊗ᴸ_{A'} N`.

## Main results

* `RingTheory.TorIndependence.isIso_ringHomSquareComparison_derivedTensor`: the statement.

## References

* [Stacks Project, Tag 068I](https://stacks.math.columbia.edu/tag/068I)
* [Stacks Project, Tag 0DKI](https://stacks.math.columbia.edu/tag/0DKI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CochainComplex.ExtendScalars CochainComplex.DerivedTensor

universe u

namespace RingTheory.TorIndependence

attribute [local instance] HasDerivedCategory.standard

section Projection

variable {A A' : Type u} [CommRing A] [CommRing A'] (h : A →+* A')

/-- The extension of scalars of a K-flat complex is K-flat. -/
theorem kFlat_mapCochainComplex (E : CochainComplex (ModuleCat.{u} A) ℤ) (hE : E.KFlat) :
    ((mapCochainComplex h).obj E).KFlat :=
  CochainComplex.KFlat.ScalarBaseChange.kFlat_extendScalars.{u, u, u} h E hE

/-- The composite of six commutative squares is commutative. -/
theorem comp_six_squares {C : Type*} [Category C] {x₀ x₁ x₂ x₃ x₄ x₅ x₆ y₀ y₁ y₂ y₃ y₄ y₅ y₆ : C}
    (a₀ : x₀ ⟶ y₀) (a₁ : x₁ ⟶ y₁) (a₂ : x₂ ⟶ y₂) (a₃ : x₃ ⟶ y₃) (a₄ : x₄ ⟶ y₄) (a₅ : x₅ ⟶ y₅)
    (a₆ : x₆ ⟶ y₆) (p₁ : x₀ ⟶ x₁) (p₂ : x₁ ⟶ x₂) (p₃ : x₂ ⟶ x₃) (p₄ : x₃ ⟶ x₄) (p₅ : x₄ ⟶ x₅)
    (p₆ : x₅ ⟶ x₆) (q₁ : y₀ ⟶ y₁) (q₂ : y₁ ⟶ y₂) (q₃ : y₂ ⟶ y₃) (q₄ : y₃ ⟶ y₄) (q₅ : y₄ ⟶ y₅)
    (q₆ : y₅ ⟶ y₆) (s₁ : a₀ ≫ q₁ = p₁ ≫ a₁) (s₂ : a₁ ≫ q₂ = p₂ ≫ a₂) (s₃ : a₂ ≫ q₃ = p₃ ≫ a₃)
    (s₄ : a₃ ≫ q₄ = p₄ ≫ a₄) (s₅ : a₄ ≫ q₅ = p₅ ≫ a₅) (s₆ : a₅ ≫ q₆ = p₆ ≫ a₆) :
    a₀ ≫ q₁ ≫ q₂ ≫ q₃ ≫ q₄ ≫ q₅ ≫ q₆ = (p₁ ≫ p₂ ≫ p₃ ≫ p₄ ≫ p₅ ≫ p₆) ≫ a₆ := by
  rw [reassoc_of% s₁, reassoc_of% s₂, reassoc_of% s₃, reassoc_of% s₄, reassoc_of% s₅, s₆]
  simp only [Category.assoc]

/-- The image of a commutative square under a functor is commutative. -/
theorem map_square {C D : Type*} [Category C] [Category D] (G : C ⥤ D) {w x y z : C}
    {a : w ⟶ x} {b : x ⟶ z} {c : w ⟶ y} {d : y ⟶ z} (e : a ≫ b = c ≫ d) :
    G.map a ≫ G.map b = G.map c ≫ G.map d := by
  rw [← G.map_comp, e, G.map_comp]

/-- The projection formula `E ⊗ᴸ_A L ≅ (E ⊗ᴸ_A A') ⊗ᴸ_{A'} L` for a complex `L` of `A'`-modules and
a K-flat complex `E` of `A`-modules. -/
def derivedProjectionIsoQApp (E : CochainComplex (ModuleCat.{u} A) ℤ) (hE : E.KFlat)
    (L : CochainComplex (ModuleCat.{u} A') ℤ) :
    ((canonicalDerivedTensorProduct A).tensor.obj (DerivedCategory.Q.obj E)).obj
        ((ModuleCat.restrictScalars.{u} h).mapDerivedCategory.obj (DerivedCategory.Q.obj L)) ≅
      (ModuleCat.restrictScalars.{u} h).mapDerivedCategory.obj
        (((canonicalDerivedTensorProduct A').tensor.obj
          ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
            h).functor.obj (DerivedCategory.Q.obj E))).obj (DerivedCategory.Q.obj L)) :=
  ((canonicalDerivedTensorProduct A).tensor.obj (DerivedCategory.Q.obj E)).mapIso
      ((ModuleCat.restrictScalars.{u} h).mapDerivedCategoryFactors.app L) ≪≫
    ((canonicalDerivedTensorProduct A).kFlatLeftComparison E hE).app
      ((CochainComplex.restrictScalarsLarge.{u, u, u} h).obj L) ≪≫
    DerivedCategory.Q.mapIso (asIso (leftProjectionMap h E L)) ≪≫
    ((ModuleCat.restrictScalars.{u} h).mapDerivedCategoryFactors.app
      ((mapCochainComplex h).obj E ⊗ L)).symm ≪≫
    (ModuleCat.restrictScalars.{u} h).mapDerivedCategory.mapIso
      (((canonicalDerivedTensorProduct A').kFlatLeftComparison ((mapCochainComplex h).obj E)
        (kFlat_mapCochainComplex h E hE)).app L).symm ≪≫
    (ModuleCat.restrictScalars.{u} h).mapDerivedCategory.mapIso
      (((canonicalDerivedTensorProduct A').tensor.mapIso
        (@asIso _ _ _ _ ((extensionComparison h).app E)
          (isIso_extensionComparison_app h E hE))).symm.app (DerivedCategory.Q.obj L))

/-- The projection formula `E ⊗ᴸ_A N ≅ (E ⊗ᴸ_A A') ⊗ᴸ_{A'} N` for complexes `N` of `A'`-modules and
K-flat `E`. -/
def derivedProjectionIsoQ (E : CochainComplex (ModuleCat.{u} A) ℤ) (hE : E.KFlat) :
    DerivedCategory.Q ⋙ ((ModuleCat.restrictScalars.{u} h).mapDerivedCategory ⋙
        (canonicalDerivedTensorProduct A).tensor.obj (DerivedCategory.Q.obj E)) ≅
      DerivedCategory.Q ⋙ ((canonicalDerivedTensorProduct A').tensor.obj
          ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
            h).functor.obj (DerivedCategory.Q.obj E)) ⋙
        (ModuleCat.restrictScalars.{u} h).mapDerivedCategory) :=
  NatIso.ofComponents (derivedProjectionIsoQApp h E hE)
    (fun {L L'} v ↦ by
      have := isIso_extensionComparison_app h E hE
      have s₆ := map_square (ModuleCat.restrictScalars.{u} h).mapDerivedCategory
        (((canonicalDerivedTensorProduct A').tensor.map
          (inv ((extensionComparison h).app E))).naturality (DerivedCategory.Q.map v))
      have := comp_six_squares _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (map_square ((canonicalDerivedTensorProduct A).tensor.obj (DerivedCategory.Q.obj E))
          ((ModuleCat.restrictScalars.{u} h).mapDerivedCategoryFactors.hom.naturality v))
        (((canonicalDerivedTensorProduct A).kFlatLeftComparison E hE).hom.naturality
          ((CochainComplex.restrictScalarsLarge.{u, u, u} h).map v))
        (map_square DerivedCategory.Q (leftProjectionMap_naturality_right h E v))
        ((ModuleCat.restrictScalars.{u} h).mapDerivedCategoryFactors.inv.naturality
          ((mapCochainComplex h).obj E ◁ v))
        (map_square (ModuleCat.restrictScalars.{u} h).mapDerivedCategory
          (((canonicalDerivedTensorProduct A').kFlatLeftComparison ((mapCochainComplex h).obj E)
            (kFlat_mapCochainComplex h E hE)).inv.naturality v))
        s₆
      simp only [Functor.comp_map] at this
      exact this)

/-- The projection formula `E ⊗ᴸ_A N ≅ (E ⊗ᴸ_A A') ⊗ᴸ_{A'} N` in `D(A)`, natural in `N` in `D(A')`,
for a K-flat complex `E` of `A`-modules. -/
def derivedProjectionIso (E : CochainComplex (ModuleCat.{u} A) ℤ) (hE : E.KFlat) :
    (ModuleCat.restrictScalars.{u} h).mapDerivedCategory ⋙
        (canonicalDerivedTensorProduct A).tensor.obj (DerivedCategory.Q.obj E) ≅
      (canonicalDerivedTensorProduct A').tensor.obj
          ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
            h).functor.obj (DerivedCategory.Q.obj E)) ⋙
        (ModuleCat.restrictScalars.{u} h).mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} A') (ComplexShape.up ℤ)) _ _ _ _
    (derivedProjectionIsoQ h E hE)

/-- The projection formula in the derived category is, at a complex, that for complexes. -/
theorem derivedProjectionIso_hom_app_Q (E : CochainComplex (ModuleCat.{u} A) ℤ) (hE : E.KFlat)
    (L : CochainComplex (ModuleCat.{u} A') ℤ) :
    (derivedProjectionIso h E hE).hom.app (DerivedCategory.Q.obj L) =
      (derivedProjectionIsoQ h E hE).hom.app L := by
  simp [derivedProjectionIso]

end Projection

section Abstract

/-- If two composites of three isomorphisms are equal, then so are the composites of the inverses.
-/
theorem inv_eq_of_triple {C : Type*} [Category C] {a b c d e f : C} (X : a ≅ b) (Y : b ≅ c)
    (Z : c ≅ d) (U : a ≅ e) (V : e ≅ f) (W : f ≅ d)
    (h : X.hom ≫ Y.hom ≫ Z.hom = U.hom ≫ V.hom ≫ W.hom) :
    Z.inv ≫ Y.inv ≫ X.inv = W.inv ≫ V.inv ≫ U.inv := by
  calc Z.inv ≫ Y.inv ≫ X.inv
      = (W.inv ≫ V.inv ≫ U.inv) ≫ (X.hom ≫ Y.hom ≫ Z.hom) ≫ Z.inv ≫ Y.inv ≫ X.inv := by
        rw [h]
        simp
    _ = W.inv ≫ V.inv ≫ U.inv := by simp

/-- Let `ρh ⋙ TE ≅ TE' ⋙ ρh` be a square of functors.  Under the stated relations, if the first
composite with an image under `ρh` is an isomorphism, then so is the second. -/
theorem isIso_of_projection_chain {DA DA' : Type*} [Category DA] [Category DA']
    (ρh : DA' ⥤ DA) (TE : DA ⥤ DA) (TE' : DA' ⥤ DA') (lam : ρh ⋙ TE ≅ TE' ⋙ ρh)
    {a r₁ a₂ r₂ r₃ r₄ b : DA} {d d₂ d₃ d₄ d₅ d₆ n e₁ : DA'}
    (Qκ : a ⟶ r₁) (φh₁ : ρh.obj d ≅ r₁) (c1d : TE.obj r₁ ⟶ r₂) (c1a : TE.obj a ⟶ a₂)
    (QEk : a₂ ⟶ r₂) (hc1 : TE.map Qκ ≫ c1d = c1a ≫ QEk)
    (c' : TE.obj a ≅ b) (Qα : b ⟶ a₂) (hc' : c'.inv ≫ c1a = Qα)
    (Qm : r₂ ⟶ r₃) (φh₂ : r₃ ⟶ ρh.obj d₂) (c1d' : d₂ ⟶ e₁) (τE : e₁ ⟶ TE'.obj d)
    (hlam : lam.hom.app d = TE.map φh₁.hom ≫ c1d ≫ Qm ≫ φh₂ ≫ ρh.map (c1d' ≫ τE))
    (Qκ' : b ⟶ r₄) (Qrμ : r₄ ⟶ r₃) (hY : Qα ≫ QEk ≫ Qm = Qκ' ≫ Qrμ)
    (φh₃ : r₄ ⟶ ρh.obj d₃) (Qμ : d₃ ⟶ d₂) (hfh : Qrμ ≫ φh₂ = φh₃ ≫ ρh.map Qμ)
    (yi : d ⟶ d₄) (φ : d₄ ⟶ n) (w : d₃ ⟶ d₅) (z₁ : d₅ ⟶ d₆) (z₂ : d₆ ⟶ TE'.obj d₄)
    (hkey : Qμ ≫ c1d' ≫ τE ≫ TE'.map yi = w ≫ z₁ ≫ z₂)
    (hP : IsIso (Qκ ≫ φh₁.inv ≫ ρh.map (yi ≫ φ))) :
    IsIso (Qκ' ≫ φh₃ ≫ ρh.map (w ≫ z₁ ≫ z₂ ≫ TE'.map φ)) := by
  have key : Qκ' ≫ φh₃ ≫ ρh.map (w ≫ z₁ ≫ z₂ ≫ TE'.map φ) =
      c'.inv ≫ TE.map (Qκ ≫ φh₁.inv ≫ ρh.map (yi ≫ φ)) ≫ lam.hom.app n := by
    have hn : TE.map (ρh.map (yi ≫ φ)) ≫ lam.hom.app n =
        lam.hom.app d ≫ ρh.map (TE'.map (yi ≫ φ)) := lam.hom.naturality (yi ≫ φ)
    rw [TE.map_comp Qκ, TE.map_comp φh₁.inv, Category.assoc, Category.assoc, hn, hlam]
    simp only [Functor.map_comp, Category.assoc]
    rw [← TE.map_comp_assoc φh₁.inv, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp, reassoc_of% hc1, reassoc_of% hc', reassoc_of% hY, reassoc_of% hfh]
    have hk := congrArg ρh.map hkey
    simp only [Functor.map_comp] at hk
    rw [reassoc_of% hk]
  rw [key]
  infer_instance

end Abstract

section KFlat

variable {R A R' A' : Type u} [CommRing R] [CommRing A] [CommRing R'] [CommRing A']
  (f : R →+* A) (g : R →+* R') (h : A →+* A') (i : R' →+* A') (sq : h.comp f = i.comp g)

/-- The isomorphism `(K ⊗ᴸ_A L) ⊗ᴸ_A A' ≅ (K ⊗ᴸ_A A') ⊗ᴸ_{A'} (L ⊗ᴸ_A A')` of [Stacks, Tag 068I].
-/
abbrev extensionTensorIso :=
  derivedExtensionScalarsTensorIso.{u, u, u} h (canonicalDerivedTensorProduct A).toGeneral
    (canonicalDerivedTensorProduct A').toGeneral
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} h)

/-- For complexes `E` and `P` of `A`-modules, the map `E ⊗ (P ⊗ (A ⊗_R F)) ⟶ A' ⊗_A (E ⊗ P)` given
by that for `P` and the projection formula is that for `E ⊗ P`. -/
private theorem associator_hom_comp_whiskerLeft_resolutionModelMap
    (F : CochainComplex (ModuleCat.{u} R) ℤ)
    (q : F ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj
      ((ModuleCat.restrictScalars.{u} g).obj (ModuleCat.of R' R')))
    (E P : CochainComplex (ModuleCat.{u} A) ℤ) :
    (α_ E P ((mapCochainComplex f).obj F)).hom ≫ (E ◁ resolutionModelMap f g h i sq F q P) ≫
        leftProjectionMap h E ((mapCochainComplex h).obj P) =
      resolutionModelMap f g h i sq F q (E ⊗ P) ≫
        (CochainComplex.restrictScalarsLarge.{u, u, u} h).map
          (extendScalarsMonoidalIso h E P).inv := by
  rw [← cancel_epi (α_ E P ((mapCochainComplex f).obj F)).inv, Iso.inv_hom_id_assoc,
    reassoc_of% (resolutionModelMap_tensor f g h i sq F q E P), ← Functor.map_comp,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]

/-- The isomorphism `(E ⊗ᴸ_A P) ⊗ᴸ_A A' ≅ (E ⊗ᴸ_A A') ⊗ᴸ_{A'} (P ⊗ᴸ_A A')` for K-flat complexes is
that of the complexes. -/
private theorem extensionTensorIso_comparison (E P : CochainComplex (ModuleCat.{u} A) ℤ)
    (hE : E.KFlat) (hP : P.KFlat) :
    ((canonicalDerivedTensorProduct A').tensor.obj
          ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
            h).functor.obj (DerivedCategory.Q.obj E))).map ((extensionComparison h).app P) ≫
        ((canonicalDerivedTensorProduct A').tensor.map ((extensionComparison h).app E)).app
          (DerivedCategory.Q.obj ((mapCochainComplex h).obj P)) ≫
        ((canonicalDerivedTensorProduct A').comparison _ _ (kFlat_mapCochainComplex h E hE)
          (kFlat_mapCochainComplex h P hP)).hom ≫
        DerivedCategory.Q.map (extendScalarsMonoidalIso h E P).hom =
      (extensionTensorIso h).iso.hom.app (DerivedCategory.Q.obj E, DerivedCategory.Q.obj P) ≫
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          h).functor.map ((canonicalDerivedTensorProduct A).comparison E P hE hP).hom ≫
        (extensionComparison h).app (E ⊗ P) := by
  obtain ⟨hFK, hFL, e, he, heq⟩ := (extensionTensorIso h).comparison E P hE hP
  have t1 : ((canonicalDerivedTensorProduct A').toGeneral.comparison _ _ hFK hFL).hom =
      ((canonicalDerivedTensorProduct A').comparison _ _ (kFlat_mapCochainComplex h E hE)
        (kFlat_mapCochainComplex h P hP)).hom := rfl
  have t3 : DerivedCategory.Q.map e.hom =
      DerivedCategory.Q.map (extendScalarsMonoidalIso h E P).hom :=
    congrArg DerivedCategory.Q.map
      (IsTensorBaseChangeIso.hom_eq_extendScalarsMonoidalIso_hom h E P he)
  rw [t1, t3] at heq
  have nat := ((canonicalDerivedTensorProduct A').tensor.map
    ((extensionComparison h).app E)).naturality ((extensionComparison h).app P)
  rw [reassoc_of% nat]
  exact heq

/-- The inverse form of `extensionTensorIso_comparison`. -/
private theorem map_extendScalarsMonoidalIso_inv_comp (E P : CochainComplex (ModuleCat.{u} A) ℤ)
    (hE : E.KFlat) (hP : P.KFlat) :
    haveI := isIso_extensionComparison_app h P hP
    haveI := isIso_extensionComparison_app h E hE
    haveI := isIso_extensionComparison_app h (E ⊗ P) (CochainComplex.KFlat.tensor A E P hE hP)
    DerivedCategory.Q.map (extendScalarsMonoidalIso h E P).inv ≫
        ((canonicalDerivedTensorProduct A').kFlatLeftComparison ((mapCochainComplex h).obj E)
          (kFlat_mapCochainComplex h E hE)).inv.app ((mapCochainComplex h).obj P) ≫
        ((canonicalDerivedTensorProduct A').tensor.map (inv ((extensionComparison h).app E))).app
          (DerivedCategory.Q.obj ((mapCochainComplex h).obj P)) ≫
        ((canonicalDerivedTensorProduct A').tensor.obj
          ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
            h).functor.obj (DerivedCategory.Q.obj E))).map (inv ((extensionComparison h).app P)) =
      inv ((extensionComparison h).app (E ⊗ P)) ≫
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          h).functor.map ((canonicalDerivedTensorProduct A).comparison E P hE hP).inv ≫
        (extensionTensorIso h).iso.inv.app (DerivedCategory.Q.obj E, DerivedCategory.Q.obj P) := by
  have hcP := isIso_extensionComparison_app h P hP
  have hcE := isIso_extensionComparison_app h E hE
  have hcEP := isIso_extensionComparison_app h (E ⊗ P) (CochainComplex.KFlat.tensor A E P hE hP)
  have key := inv_eq_of_triple
    (((canonicalDerivedTensorProduct A').tensor.obj
        ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          h).functor.obj (DerivedCategory.Q.obj E))).mapIso
        (asIso ((extensionComparison h).app P)) ≪≫
      (((canonicalDerivedTensorProduct A').tensor.mapIso
        (asIso ((extensionComparison h).app E))).app
          (DerivedCategory.Q.obj ((mapCochainComplex h).obj P))))
    ((canonicalDerivedTensorProduct A').comparison _ _ (kFlat_mapCochainComplex h E hE)
      (kFlat_mapCochainComplex h P hP))
    (DerivedCategory.Q.mapIso (extendScalarsMonoidalIso h E P))
    ((extensionTensorIso h).iso.app (DerivedCategory.Q.obj E, DerivedCategory.Q.obj P))
    ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      h).functor.mapIso ((canonicalDerivedTensorProduct A).comparison E P hE hP))
    (asIso ((extensionComparison h).app (E ⊗ P)))
    (by
      simp only [Iso.trans_hom, Category.assoc, Functor.mapIso_hom, asIso_hom, Iso.app_hom]
      exact extensionTensorIso_comparison h E P hE hP)
  simp only [Iso.trans_inv, Functor.mapIso_inv, asIso_inv, Iso.app_inv] at key
  refine Eq.trans ?_ key
  simp only [Functor.map_inv]
  exact congrArg (_ ≫ · ≫ _) (congrArg Iso.inv
    ((canonicalDerivedTensorProduct A').kFlatLeftComparison_app_of_kFlat
      ((mapCochainComplex h).obj E) (kFlat_mapCochainComplex h E hE)
      ((mapCochainComplex h).obj P) (kFlat_mapCochainComplex h P hP)))

/-- Let `E` and `P` be K-flat complexes of `A`-modules and `φ : P ⊗ᴸ_A A' ⟶ N`.  If `P ⊗_A (A ⊗_R
F) ⟶ P ⊗ᴸ_A A' ⟶ N` is an isomorphism in `D(A)`, then so is the corresponding map for `E ⊗_A P` and
`(E ⊗ᴸ_A A') ⊗ᴸ_{A'} φ`. -/
theorem isIso_model_tensor (F : CochainComplex (ModuleCat.{u} R) ℤ)
    (q : F ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj
      ((ModuleCat.restrictScalars.{u} g).obj (ModuleCat.of R' R')))
    (E P : CochainComplex (ModuleCat.{u} A) ℤ) (hE : E.KFlat) (hP : P.KFlat)
    {N : DerivedCategory (ModuleCat.{u} A')}
    (φ : (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      h).functor.obj (DerivedCategory.Q.obj P) ⟶ N)
    (hφ : haveI := isIso_extensionComparison_app h P hP
      IsIso (DerivedCategory.Q.map (resolutionModelMap f g h i sq F q P) ≫
        (ModuleCat.restrictScalars.{u} h).mapDerivedCategoryFactors.inv.app
          ((mapCochainComplex h).obj P) ≫
        (ModuleCat.restrictScalars.{u} h).mapDerivedCategory.map
          (inv ((extensionComparison h).app P) ≫ φ))) :
    haveI := isIso_extensionComparison_app h (E ⊗ P)
      (CochainComplex.KFlat.tensor A E P hE hP)
    IsIso (DerivedCategory.Q.map (resolutionModelMap f g h i sq F q (E ⊗ P)) ≫
        (ModuleCat.restrictScalars.{u} h).mapDerivedCategoryFactors.inv.app
          ((mapCochainComplex h).obj (E ⊗ P)) ≫
        (ModuleCat.restrictScalars.{u} h).mapDerivedCategory.map
          (inv ((extensionComparison h).app (E ⊗ P)) ≫
            (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
              h).functor.map ((canonicalDerivedTensorProduct A).comparison E P hE hP).inv ≫
            (extensionTensorIso h).iso.inv.app (DerivedCategory.Q.obj E, DerivedCategory.Q.obj P) ≫
            ((canonicalDerivedTensorProduct A').tensor.obj
              ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
                h).functor.obj (DerivedCategory.Q.obj E))).map φ)) := by
  have hcP := isIso_extensionComparison_app h P hP
  have hcE := isIso_extensionComparison_app h E hE
  have hcEP := isIso_extensionComparison_app h (E ⊗ P) (CochainComplex.KFlat.tensor A E P hE hP)
  let V := (mapCochainComplex f).obj F
  let κ := resolutionModelMap f g h i sq F q P
  let c := (canonicalDerivedTensorProduct A).kFlatLeftComparison E hE
  let c' := (canonicalDerivedTensorProduct A').kFlatLeftComparison ((mapCochainComplex h).obj E)
    (kFlat_mapCochainComplex h E hE)
  let fh := (ModuleCat.restrictScalars.{u} h).mapDerivedCategoryFactors
  let μ := extendScalarsMonoidalIso h E P
  refine isIso_of_projection_chain _ _ _ (derivedProjectionIso h E hE)
    (DerivedCategory.Q.map κ) (fh.app ((mapCochainComplex h).obj P))
    (c.hom.app _) (c.hom.app (P ⊗ V)) (DerivedCategory.Q.map (E ◁ κ)) (c.hom.naturality κ)
    (c.app (P ⊗ V) ≪≫ DerivedCategory.Q.mapIso (α_ E P V).symm)
    (DerivedCategory.Q.map (α_ E P V).hom) (by simp)
    (DerivedCategory.Q.map (leftProjectionMap h E ((mapCochainComplex h).obj P)))
    (fh.inv.app ((mapCochainComplex h).obj E ⊗ (mapCochainComplex h).obj P))
    (c'.inv.app ((mapCochainComplex h).obj P))
    (((canonicalDerivedTensorProduct A').tensor.map (inv ((extensionComparison h).app E))).app
      (DerivedCategory.Q.obj ((mapCochainComplex h).obj P)))
    ((derivedProjectionIso_hom_app_Q h E hE _).trans (congrArg (_ ≫ _ ≫ _ ≫ _ ≫ ·)
      ((ModuleCat.restrictScalars.{u} h).mapDerivedCategory.map_comp _ _).symm)) _
    (DerivedCategory.Q.map ((CochainComplex.restrictScalarsLarge.{u, u, u} h).map μ.inv)) ?_ _
    (DerivedCategory.Q.map μ.inv) (fh.inv.naturality μ.inv) (inv ((extensionComparison h).app P))
    φ _ _ _ (map_extendScalarsMonoidalIso_inv_comp h E P hE hP) hφ
  simp only [← Functor.map_comp]
  exact congrArg DerivedCategory.Q.map
    (associator_hom_comp_whiskerLeft_resolutionModelMap f g h i sq F q E P)

end KFlat

section Final

/-- Let `τ : G ⟶ D ⋙ ρ` be a natural transformation, `c : M ≅ M'` and `y : D(M) ⟶ N`.  Then
`τ_M ≫ ρ(y)` is an isomorphism if and only if `τ_{M'} ≫ ρ(D(c⁻¹) ≫ y)` is one. -/
private theorem isIso_app_comp_map_iff {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂] [Category C₃]
    {G : C₁ ⥤ C₃} {D : C₁ ⥤ C₂} {ρ : C₂ ⥤ C₃} (τ : G ⟶ D ⋙ ρ) {M M' : C₁} (c : M ≅ M') {N : C₂}
    (y : D.obj M ⟶ N) :
    IsIso (τ.app M ≫ ρ.map y) ↔ IsIso (τ.app M' ≫ ρ.map (D.map c.inv ≫ y)) := by
  have h : τ.app M' ≫ ρ.map (D.map c.inv ≫ y) = G.map c.inv ≫ τ.app M ≫ ρ.map y := by
    rw [ρ.map_comp, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ ρ.map y) (τ.naturality c.inv).symm
  rw [h]
  exact (isIso_comp_left_iff (G.map c.inv) _).symm

/-- If `a ≫ b = c ≫ d ≫ e`, `m ≫ n = d ≫ ℓ` and `ℓ = e ≫ k`, then `a ≫ b ≫ k = (c ≫ m) ≫ n`. -/
theorem comp_chain_aux {C : Type*} [Category C] {x₀ x₁ x₂ x₃ x₄ x₅ : C} (a : x₀ ⟶ x₁)
    (b : x₁ ⟶ x₂) (c : x₀ ⟶ x₃) (d : x₃ ⟶ x₄) (e : x₄ ⟶ x₂) (k : x₂ ⟶ x₅) {y : C}
    (m : x₃ ⟶ y) (n : y ⟶ x₅) (ℓ : x₄ ⟶ x₅) (hε : a ≫ b = c ≫ d ≫ e) (hT : m ≫ n = d ≫ ℓ)
    (hℓ : ℓ = e ≫ k) : a ≫ b ≫ k = (c ≫ m) ≫ n := by
  rw [Category.assoc c m n, hT, hℓ, ← Category.assoc, hε]
  simp only [Category.assoc]

variable {R A R' A' : Type u} [CommRing R] [CommRing A] [CommRing R'] [CommRing A']
  (f : R →+* A) (g : R →+* R') (h : A →+* A') (i : R' →+* A') (sq : h.comp f = i.comp g)

/-- The statement `isIso_ringHomSquareComparison_derivedTensor` for K-flat complexes. -/
theorem isIso_ringHomSquareComparison_derivedTensor_kFlat
    (E P : CochainComplex (ModuleCat.{u} A) ℤ) (hE : E.KFlat) (hP : P.KFlat)
    {N : DerivedCategory (ModuleCat.{u} A')}
    (φ : (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      h).functor.obj (DerivedCategory.Q.obj P) ⟶ N)
    (hφ : IsIso ((ringHomSquareComparison f g h i sq).app (DerivedCategory.Q.obj P) ≫
        (ModuleCat.restrictScalars.{u} i).mapDerivedCategory.map φ)) :
    IsIso ((ringHomSquareComparison f g h i sq).app
        (((canonicalDerivedTensorProduct A).tensor.obj (DerivedCategory.Q.obj E)).obj
          (DerivedCategory.Q.obj P)) ≫
      (ModuleCat.restrictScalars.{u} i).mapDerivedCategory.map
        ((extensionTensorIso h).iso.inv.app (DerivedCategory.Q.obj E, DerivedCategory.Q.obj P) ≫
          ((canonicalDerivedTensorProduct A').tensor.obj
            ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
              h).functor.obj (DerivedCategory.Q.obj E))).map φ)) := by
  obtain ⟨F, q, hF, -, hq, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u, u}
    ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj
      ((ModuleCat.restrictScalars.{u} g).obj (ModuleCat.of R' R')))
  exact (isIso_app_comp_map_iff (ringHomSquareComparison f g h i sq)
    ((canonicalDerivedTensorProduct A).comparison E P hE hP) _).mpr
    ((isIso_ringHomSquareComparison_comp_iff_model f g h i sq F hF q (E ⊗ P)
      (CochainComplex.KFlat.tensor A E P hE hP) _).mpr
      (isIso_model_tensor f g h i sq F q E P hE hP φ
        ((isIso_ringHomSquareComparison_comp_iff_model f g h i sq F hF q P hP φ).mp hφ)))

/-- Let `E` and `M` be in `D(A)` and `φ : M ⊗ᴸ_A A' ⟶ N`.  If `M ⊗ᴸ_R R' ⟶ M ⊗ᴸ_A A' ⟶ N` is an
isomorphism, then so is `(E ⊗ᴸ_A M) ⊗ᴸ_R R' ⟶ (E ⊗ᴸ_A M) ⊗ᴸ_A A' ≅ (E ⊗ᴸ_A A') ⊗ᴸ_{A'} (M ⊗ᴸ_A A')
⟶ (E ⊗ᴸ_A A') ⊗ᴸ_{A'} N`.  See [Stacks, Tag 0DKI], part (1). -/
theorem isIso_ringHomSquareComparison_derivedTensor (E M : DerivedCategory (ModuleCat.{u} A))
    {N : DerivedCategory (ModuleCat.{u} A')}
    (φ : (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      h).functor.obj M ⟶ N)
    (hφ : IsIso ((ringHomSquareComparison f g h i sq).app M ≫
        (ModuleCat.restrictScalars.{u} i).mapDerivedCategory.map φ)) :
    IsIso ((ringHomSquareComparison f g h i sq).app
        (((canonicalDerivedTensorProduct A).tensor.obj E).obj M) ≫
      (ModuleCat.restrictScalars.{u} i).mapDerivedCategory.map
        ((extensionTensorIso h).iso.inv.app (E, M) ≫
          ((canonicalDerivedTensorProduct A').tensor.obj
            ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
              h).functor.obj E)).map φ)) := by
  obtain ⟨E₀, hE₀, ⟨eE⟩⟩ := CochainComplex.DerivedExtensionScalars.exists_kFlat_model.{u, u, u} E
  obtain ⟨P, hP, ⟨eM⟩⟩ := CochainComplex.DerivedExtensionScalars.exists_kFlat_model.{u, u, u} M
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} h
  let T := (canonicalDerivedTensorProduct A).tensor
  let T' := (canonicalDerivedTensorProduct A').tensor
  let ρ := (ModuleCat.restrictScalars.{u} i).mapDerivedCategory
  let σ := ringHomSquareComparison f g h i sq
  let φ₀ := D.functor.map eM.inv ≫ φ
  have hK := isIso_ringHomSquareComparison_derivedTensor_kFlat f g h i sq E₀ P hE₀ hP φ₀
    ((isIso_app_comp_map_iff σ eM φ).mp hφ)
  let c : (T.obj E).obj M ≅ (T.obj (DerivedCategory.Q.obj E₀)).obj (DerivedCategory.Q.obj P) :=
    (Functor.uncurry.obj T).mapIso
      (Iso.prod eE eM : (E, M) ≅ (DerivedCategory.Q.obj E₀, DerivedCategory.Q.obj P))
  refine (isIso_app_comp_map_iff σ c _).mpr ?_
  have hε : D.functor.map c.inv ≫ (extensionTensorIso h).iso.inv.app (E, M) =
      (extensionTensorIso h).iso.inv.app (DerivedCategory.Q.obj E₀, DerivedCategory.Q.obj P) ≫
        (T'.map (D.functor.map eE.inv)).app _ ≫ (T'.obj (D.functor.obj E)).map
          (D.functor.map eM.inv) :=
    (extensionTensorIso h).iso.inv.naturality
      (X := (DerivedCategory.Q.obj E₀, DerivedCategory.Q.obj P)) (Y := (E, M)) (eE.inv, eM.inv)
  have key := comp_chain_aux _ _ _ _ _ ((T'.obj (D.functor.obj E)).map φ)
    ((T'.obj (D.functor.obj (DerivedCategory.Q.obj E₀))).map φ₀)
    ((T'.map (D.functor.map eE.inv)).app N) _ hε
    ((T'.map (D.functor.map eE.inv)).naturality φ₀) ((T'.obj (D.functor.obj E)).map_comp _ _)
  have h := (congrArg (fun y ↦ σ.app _ ≫ ρ.map y) key).trans
    ((congrArg (_ ≫ ·) (ρ.map_comp _ _)).trans (Category.assoc _ _ _).symm)
  exact (congrArg IsIso h).mpr (IsIso.comp_isIso' hK inferInstance)

end Final

end RingTheory.TorIndependence

end
