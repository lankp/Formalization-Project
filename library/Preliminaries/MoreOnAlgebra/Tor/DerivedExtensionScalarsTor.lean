/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedExtensionScalarsTor.lean
StacksFrontier/Homology/Tor/DerivedExtensionScalarsTorObj.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Preliminaries.DerivedCategories.Embedding.ExtendMap
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Composition
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars

/-!
# Derived extension of scalars of a module and Tor

Let `f : R →+* R'` be a homomorphism of commutative rings and `M` an `R`-module. The cohomology of
`M ⊗ᴸ_R R'` in degree `-i` is the `i`-th left derived functor of extension of scalars at `M`; as an
`R`-module it is `Torᵢ(R', M)`. Both isomorphisms are natural in `M`.

## Main definitions

* `RingTheory.TorIndependence.derivedExtensionComparisonIso`: derived extension of scalars is
  degreewise extension at a complex where the comparison is an isomorphism, such as a projective
  resolution.
* `RingTheory.TorIndependence.derivedExtensionSingleIsoLeftDerived`: the isomorphism with the left
  derived functor.
* `RingTheory.TorIndependence.derivedExtensionSingleIsoTor`: the isomorphism with Tor.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CochainComplex.DerivedExtensionScalars

attribute [local implicit_reducible]
  CochainComplex.DerivedExtensionScalars.extensionOfScalarsComplexGeneral
  CochainComplex.DerivedExtensionScalars.extensionOfScalarsComplex
  CategoryTheory.ProjectiveResolution.cochainComplex

universe u w v₁ v₂ u₁ u₂

namespace RingTheory.TorIndependence

section

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  [Abelian C] [HasProjectiveResolutions C] [Abelian D]

/-- The `i`-th left derived functor of `F` at `M` is the homology of `F` on a projective resolution
of `M`. -/
def leftDerivedHomologyIso (F : C ⥤ D) [F.Additive] {M : C} (P : ProjectiveResolution M)
    (i : ℕ) :
    (F.mapHomologicalComplex (ComplexShape.down ℕ) ⋙
        HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) i).obj P.complex ≅
      (F.leftDerived i).obj M :=
  (P.isoLeftDerivedObj F i).symm

/-- The isomorphism `leftDerivedHomologyIso` is natural in `M`, along a morphism of resolutions that
lifts `g`. -/
theorem leftDerivedHomologyIso_hom_naturality (F : C ⥤ D) [F.Additive] {M N : C} (g : M ⟶ N)
    (P : ProjectiveResolution M) (P' : ProjectiveResolution N) (φ : P.complex ⟶ P'.complex)
    (comm : φ.f 0 ≫ P'.π.f 0 = P.π.f 0 ≫ g) (i : ℕ) :
    (F.mapHomologicalComplex (ComplexShape.down ℕ) ⋙
        HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) i).map φ ≫
        (leftDerivedHomologyIso F P' i).hom =
      (leftDerivedHomologyIso F P i).hom ≫ (F.leftDerived i).map g :=
  (ProjectiveResolution.isoLeftDerivedObj_inv_naturality g P P' φ comm F i).symm

end

section

variable {R R' : Type u} [CommRing R] [CommRing R']
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w} (ModuleCat.{u} R')]

/-- The comparison is an isomorphism at the cochain complex of a projective resolution. -/
instance isIso_comparison_app_cochainComplex (f : R →+* R') {M : ModuleCat.{u} R}
    (P : ProjectiveResolution M) :
    IsIso ((totalDerivedExtensionScalars.{u, u, u, w, w} f).comparison.app P.cochainComplex) :=
  (totalDerivedExtensionScalars.{u, u, u, w, w} f).comparison_isIso_of_projective
    P.cochainComplex 0

/-- The comparison is an isomorphism at a projective resolution, extended to a complex indexed by
`ℤ`. -/
instance isIso_comparison_app_extend (f : R →+* R') {M : ModuleCat.{u} R}
    (P : ProjectiveResolution M) :
    IsIso ((totalDerivedExtensionScalars.{u, u, u, w, w} f).comparison.app
      (P.complex.extend ComplexShape.embeddingDownNat)) :=
  (totalDerivedExtensionScalars.{u, u, u, w, w} f).comparison_isIso_of_projective
    P.cochainComplex 0

/-- Derived extension of scalars is degreewise extension of scalars at a complex where the
comparison is an isomorphism. -/
def derivedExtensionComparisonIso (f : R →+* R') (P : CochainComplex (ModuleCat.{u} R) ℤ)
    [IsIso ((totalDerivedExtensionScalars.{u, u, u, w, w} f).comparison.app P)] :
    (totalDerivedExtensionScalars.{u, u, u, w, w} f).functor.obj (DerivedCategory.Q.obj P) ≅
      DerivedCategory.Q.obj
        (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P) :=
  asIso ((totalDerivedExtensionScalars.{u, u, u, w, w} f).comparison.app P)

/-- The isomorphism `derivedExtensionComparisonIso` is natural in the complex. -/
theorem derivedExtensionComparisonIso_hom_naturality (f : R →+* R')
    {P P' : CochainComplex (ModuleCat.{u} R) ℤ}
    [IsIso ((totalDerivedExtensionScalars.{u, u, u, w, w} f).comparison.app P)]
    [IsIso ((totalDerivedExtensionScalars.{u, u, u, w, w} f).comparison.app P')] (ψ : P ⟶ P') :
    (totalDerivedExtensionScalars.{u, u, u, w, w} f).functor.map (DerivedCategory.Q.map ψ) ≫
        (derivedExtensionComparisonIso f P').hom =
      (derivedExtensionComparisonIso f P).hom ≫
        DerivedCategory.Q.map
          (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).map ψ) :=
  (totalDerivedExtensionScalars.{u, u, u, w, w} f).comparison.naturality ψ

/-- The cohomology of the image of a complex in the derived category is that of the complex. -/
def derivedHomologyIso (n : ℤ) (K : CochainComplex (ModuleCat.{u} R') ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R') n).obj (DerivedCategory.Q.obj K) ≅
      K.homology n :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R') n).app K

/-- The isomorphism `derivedHomologyIso` is natural in the complex. -/
theorem derivedHomologyIso_hom_naturality (n : ℤ)
    {K L : CochainComplex (ModuleCat.{u} R') ℤ} (χ : K ⟶ L) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R') n).map (DerivedCategory.Q.map χ) ≫
        (derivedHomologyIso n L).hom =
      (derivedHomologyIso n K).hom ≫ HomologicalComplex.homologyMap χ n :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R') n).hom.naturality χ

/-- A projective resolution of `M` is isomorphic to `M[0]` in the derived category. -/
def projectiveResolutionIsoSingle {M : ModuleCat.{u} R} (P : ProjectiveResolution M) :
    DerivedCategory.Q.obj P.cochainComplex ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M :=
  asIso (DerivedCategory.Q.map P.π')

/-- The isomorphism `projectiveResolutionIsoSingle` is natural along a morphism of resolutions that
lifts `g`. -/
theorem projectiveResolutionIsoSingle_hom_naturality {M N : ModuleCat.{u} R} (g : M ⟶ N)
    (P : ProjectiveResolution M) (P' : ProjectiveResolution N)
    (ψ : P.cochainComplex ⟶ P'.cochainComplex)
    (hψ : ψ ≫ P'.π' = P.π' ≫ (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).map g) :
    DerivedCategory.Q.map ψ ≫ (projectiveResolutionIsoSingle P').hom =
      (projectiveResolutionIsoSingle P).hom ≫
        (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map g := by
  dsimp only [projectiveResolutionIsoSingle, asIso_hom]
  change DerivedCategory.Q.map ψ ≫ DerivedCategory.Q.map P'.π' =
    DerivedCategory.Q.map P.π' ≫
      DerivedCategory.Q.map ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).map g)
  rw [← Functor.map_comp, ← Functor.map_comp, hψ]

/-- The inverse of `projectiveResolutionIsoSingle` is natural along a morphism of resolutions that
lifts `g`. -/
theorem projectiveResolutionIsoSingle_inv_naturality {M N : ModuleCat.{u} R} (g : M ⟶ N)
    (P : ProjectiveResolution M) (P' : ProjectiveResolution N)
    (ψ : P.cochainComplex ⟶ P'.cochainComplex)
    (hψ : ψ ≫ P'.π' = P.π' ≫ (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).map g) :
    (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map g ≫
        (projectiveResolutionIsoSingle P').inv =
      (projectiveResolutionIsoSingle P).inv ≫ DerivedCategory.Q.map ψ := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  exact (projectiveResolutionIsoSingle_hom_naturality g P P' ψ hψ).symm

/-- Extension of scalars commutes with the extension of a chain complex to a complex indexed by `ℤ`,
in cohomology. -/
def extendComplexIso (f : R →+* R') (K : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℤ) :
    (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (K.extend ComplexShape.embeddingDownNat)).homology n ≅
      ((((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj K).extend ComplexShape.embeddingDownNat).homology n :=
  HomologicalComplex.homologyMapIso
    (HomologicalComplex.mapHomologicalComplexExtendIso (ModuleCat.extendScalars.{u, u, u} f)
      K ComplexShape.embeddingDownNat).symm n

omit [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w} (ModuleCat.{u} R')] in
/-- The isomorphism `extendComplexIso` is natural in the chain complex. -/
theorem extendComplexIso_hom_naturality (f : R →+* R')
    {K K' : ChainComplex (ModuleCat.{u} R) ℕ} (φ : K ⟶ K') (n : ℤ) :
    HomologicalComplex.homologyMap
        (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat)) n ≫
        (extendComplexIso f K' n).hom =
      (extendComplexIso f K n).hom ≫
        HomologicalComplex.homologyMap
          (HomologicalComplex.extendMap
            (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex
              (ComplexShape.down ℕ)).map φ) ComplexShape.embeddingDownNat) n := by
  dsimp only [extendComplexIso, HomologicalComplex.homologyMapIso, Iso.symm_hom]
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  exact congrArg (HomologicalComplex.homologyMap · n)
    (HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality
      (ModuleCat.extendScalars.{u, u, u} f) K φ ComplexShape.embeddingDownNat)

/-- The isomorphism `leftDerivedHomologyIso` for extension of scalars. -/
def isoLeftDerivedObjHomology (f : R →+* R') {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
    (i : ℕ) :
    (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj P.complex).homology i ≅
      ((ModuleCat.extendScalars.{u, u, u} f).leftDerived i).obj M :=
  (P.isoLeftDerivedObj (ModuleCat.extendScalars.{u, u, u} f) i).symm

omit [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w} (ModuleCat.{u} R')] in
/-- The isomorphism `isoLeftDerivedObjHomology` is natural in `M`, along a morphism of
resolutions that lifts `g`. -/
theorem isoLeftDerivedObjHomology_hom_naturality (f : R →+* R') {M N : ModuleCat.{u} R}
    (g : M ⟶ N) (P : ProjectiveResolution M) (P' : ProjectiveResolution N)
    (φ : P.complex ⟶ P'.complex) (comm : φ.f 0 ≫ P'.π.f 0 = P.π.f 0 ≫ g) (i : ℕ) :
    HomologicalComplex.homologyMap
        (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex
          (ComplexShape.down ℕ)).map φ) i ≫ (isoLeftDerivedObjHomology f P' i).hom =
      (isoLeftDerivedObjHomology f P i).hom ≫
        ((ModuleCat.extendScalars.{u, u, u} f).leftDerived i).map g :=
  leftDerivedHomologyIso_hom_naturality _ g P P' φ comm i

/-- The cohomology of `M ⊗ᴸ_R R'` in degree `-i` is the `i`-th left derived functor of extension of
scalars at `M`, by a projective resolution of `M`. -/
def singleDerivedExtensionIsoLeftDerivedOfResolution (f : R →+* R') {M : ModuleCat.{u} R}
    (P : ProjectiveResolution M) (i : ℕ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R') (-(i : ℤ))).obj
        ((totalDerivedExtensionScalars.{u, u, u, w, w} f).functor.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M)) ≅
      ((ModuleCat.extendScalars.{u, u, u} f).leftDerived i).obj M :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} R') (-(i : ℤ))).mapIso
      ((totalDerivedExtensionScalars.{u, u, u, w, w} f).functor.mapIso
        (projectiveResolutionIsoSingle P).symm) ≪≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R') (-(i : ℤ))).mapIso
      (derivedExtensionComparisonIso f (P.complex.extend ComplexShape.embeddingDownNat)) ≪≫
    derivedHomologyIso (-(i : ℤ))
      (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (P.complex.extend ComplexShape.embeddingDownNat)) ≪≫
    extendComplexIso f P.complex (-(i : ℤ)) ≪≫
    HomologicalComplex.extendHomologyIso
      (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj P.complex) ComplexShape.embeddingDownNat
      (ComplexShape.embeddingDownNat_f i) ≪≫
    isoLeftDerivedObjHomology f P i

private theorem singleDerivedExtensionIsoLeftDerivedOfResolution_hom_naturality_aux {R R' : Type u}
    [CommRing R] [CommRing R'] [HasDerivedCategory (ModuleCat R)]
    [HasDerivedCategory (ModuleCat R')] {f : R →+* R'} {M N : ModuleCat.{u} R} {g : M ⟶ N}
    {P : ProjectiveResolution M} {P' : ProjectiveResolution N} {φ : P.complex ⟶ P'.complex}
    (comm : φ.f 0 ≫ P'.π.f 0 = P.π.f 0 ≫ g) {i : ℕ}
    (k1 : (DerivedCategory.homologyFunctor (ModuleCat R') (-(↑i : ℤ))).map
          ((totalDerivedExtensionScalars f).functor.map
            ((DerivedCategory.singleFunctor (ModuleCat R) 0).map g)) ≫
        (DerivedCategory.homologyFunctor (ModuleCat R') (-(↑i : ℤ))).map
          ((totalDerivedExtensionScalars f).functor.map
            (projectiveResolutionIsoSingle P').inv) =
      (DerivedCategory.homologyFunctor (ModuleCat R') (-(↑i : ℤ))).map
          ((totalDerivedExtensionScalars f).functor.map (projectiveResolutionIsoSingle P).inv) ≫
        (DerivedCategory.homologyFunctor (ModuleCat R') (-(↑i : ℤ))).map
          ((totalDerivedExtensionScalars f).functor.map
            (DerivedCategory.Q.map
              (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat))))
    (k2 : (DerivedCategory.homologyFunctor (ModuleCat R') (-(↑i : ℤ))).map
          ((totalDerivedExtensionScalars f).functor.map
            (DerivedCategory.Q.map
              (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat))) ≫
        (DerivedCategory.homologyFunctor (ModuleCat R') (-(↑i : ℤ))).map
          (derivedExtensionComparisonIso f
              (HomologicalComplex.extend P'.complex ComplexShape.embeddingDownNat)).hom =
      (DerivedCategory.homologyFunctor (ModuleCat R') (-(↑i : ℤ))).map
          (derivedExtensionComparisonIso f
              (HomologicalComplex.extend P.complex ComplexShape.embeddingDownNat)).hom ≫
        (DerivedCategory.homologyFunctor (ModuleCat R') (-(↑i : ℤ))).map
          (DerivedCategory.Q.map
            (((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).map
              (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat))))
    (k3 : (DerivedCategory.homologyFunctor (ModuleCat R') (-(↑i : ℤ))).map
          (DerivedCategory.Q.map
            (((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).map
              (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat))) ≫
        (derivedHomologyIso (-(↑i : ℤ))
            (((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
              (HomologicalComplex.extend P'.complex ComplexShape.embeddingDownNat))).hom =
      (derivedHomologyIso (-(↑i : ℤ))
            (((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
              (HomologicalComplex.extend P.complex ComplexShape.embeddingDownNat))).hom ≫
        HomologicalComplex.homologyMap
          (((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).map
            (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat))
          (-(↑i : ℤ))) (k4 : HomologicalComplex.homologyMap
          (((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).map
            (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat))
          (-(↑i : ℤ)) ≫
        (extendComplexIso f P'.complex (-(↑i : ℤ))).hom =
      (extendComplexIso f P.complex (-(↑i : ℤ))).hom ≫
        HomologicalComplex.homologyMap
          (HomologicalComplex.extendMap
            (((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.down ℕ)).map φ)
            ComplexShape.embeddingDownNat)
          (-(↑i : ℤ))) :
    (DerivedCategory.homologyFunctor (ModuleCat R') (-(↑i : ℤ))).map
          ((totalDerivedExtensionScalars f).functor.map
            ((DerivedCategory.singleFunctor (ModuleCat R) 0).map g)) ≫
        (singleDerivedExtensionIsoLeftDerivedOfResolution f P' i).hom =
      (singleDerivedExtensionIsoLeftDerivedOfResolution f P i).hom ≫
        ((ModuleCat.extendScalars f).leftDerived i).map g := by
  have k5 := HomologicalComplex.extendHomologyIso_hom_naturality
    (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex
      (ComplexShape.down ℕ)).map φ) _ (ComplexShape.embeddingDownNat_f i)
  have k6 := isoLeftDerivedObjHomology_hom_naturality f g P P' φ comm i
  dsimp only [singleDerivedExtensionIsoLeftDerivedOfResolution, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom]
  simp only [Category.assoc]
  rw [reassoc_of% k1, reassoc_of% k2, reassoc_of% k3, reassoc_of% k4, reassoc_of% k5, k6]

/-- The isomorphism `singleDerivedExtensionIsoLeftDerivedOfResolution` is natural in `M`, along a
morphism of resolutions that lifts `g`. -/
theorem singleDerivedExtensionIsoLeftDerivedOfResolution_hom_naturality (f : R →+* R')
    {M N : ModuleCat.{u} R} (g : M ⟶ N)
    (P : ProjectiveResolution M) (P' : ProjectiveResolution N)
    (φ : P.complex ⟶ P'.complex)
    (comm : φ.f 0 ≫ P'.π.f 0 = P.π.f 0 ≫ g)
    (hφ : HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat ≫ P'.π' =
      P.π' ≫ (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).map g)
    (i : ℕ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R') (-(i : ℤ))).map
        ((totalDerivedExtensionScalars.{u, u, u, w, w} f).functor.map
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map g)) ≫
        (singleDerivedExtensionIsoLeftDerivedOfResolution f P' i).hom =
      (singleDerivedExtensionIsoLeftDerivedOfResolution f P i).hom ≫
        ((ModuleCat.extendScalars.{u, u, u} f).leftDerived i).map g := by
  have key : ∀ {X Y Z W : DerivedCategory (ModuleCat.{u} R')} (a : X ⟶ Y) (b : Y ⟶ W)
      (c : X ⟶ Z) (d : Z ⟶ W), a ≫ b = c ≫ d →
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R') (-(i : ℤ))).map a ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R') (-(i : ℤ))).map b =
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R') (-(i : ℤ))).map c ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R') (-(i : ℤ))).map d :=
    fun a b c d h ↦ by rw [← Functor.map_comp, ← Functor.map_comp, h]
  have k1 := key (a := (totalDerivedExtensionScalars.{u, u, u, w, w} f).functor.map
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map g))
    (b := (totalDerivedExtensionScalars.{u, u, u, w, w} f).functor.map
        (projectiveResolutionIsoSingle P').inv)
    (c := (totalDerivedExtensionScalars.{u, u, u, w, w} f).functor.map
        (projectiveResolutionIsoSingle P).inv)
    (d := (totalDerivedExtensionScalars.{u, u, u, w, w} f).functor.map
        (DerivedCategory.Q.map (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat)))
    (by
      rw [← Functor.map_comp, ← Functor.map_comp,
        projectiveResolutionIsoSingle_inv_naturality g P P'
          (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat) hφ])
  have k2 := key _ _ _ _
    (derivedExtensionComparisonIso_hom_naturality f
      (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat))
  have k3 := derivedHomologyIso_hom_naturality (R' := R') (-(i : ℤ))
    (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat))
  have k4 := extendComplexIso_hom_naturality f φ (-(i : ℤ))
  exact singleDerivedExtensionIsoLeftDerivedOfResolution_hom_naturality_aux comm k1 k2 k3 k4

omit [HasDerivedCategory.{w} (ModuleCat.{u} R)] in
/-- The lift of `g` to two projective resolutions, extended to complexes indexed by `ℤ`, is
compatible with the quasi-isomorphisms to `M[0]` and `N[0]`. -/
theorem extendMap_lift_comp_π' {M N : ModuleCat.{u} R} (g : M ⟶ N)
    (P : ProjectiveResolution M) (P' : ProjectiveResolution N) :
    HomologicalComplex.extendMap (ProjectiveResolution.lift g P P')
        ComplexShape.embeddingDownNat ≫ P'.π' =
      P.π' ≫ (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).map g :=
  have comm : (ProjectiveResolution.lift g P P').f 0 ≫ P'.π.f 0 =
      P.π.f 0 ≫ ((ChainComplex.single₀ (ModuleCat.{u} R)).map g).f 0 := by
    simpa using ProjectiveResolution.lift_commutes_zero g P P'
  ProjectiveResolution.Hom.hom'_comp_π'
    (⟨ProjectiveResolution.lift g P P', comm⟩ : ProjectiveResolution.Hom P P' g)

/-- The cohomology of `M ⊗ᴸ_R R'` in degree `-i` is the `i`-th left derived functor of extension of
scalars at `M`, naturally in `M`. -/
def derivedExtensionSingleIsoLeftDerived (f : R →+* R') (i : ℕ) :
    DerivedCategory.singleFunctor (ModuleCat.{u} R) 0 ⋙
        (totalDerivedExtensionScalars.{u, u, u, w, w} f).functor ⋙
          DerivedCategory.homologyFunctor (ModuleCat.{u} R') (-(i : ℤ)) ≅
      (ModuleCat.extendScalars.{u, u, u} f).leftDerived i :=
  NatIso.ofComponents
    (fun M ↦ singleDerivedExtensionIsoLeftDerivedOfResolution f (ProjectiveResolution.of M) i)
    (fun {M N} g ↦ singleDerivedExtensionIsoLeftDerivedOfResolution_hom_naturality f g
      (ProjectiveResolution.of M) (ProjectiveResolution.of N)
      (ProjectiveResolution.lift g _ _) (ProjectiveResolution.lift_commutes_zero g _ _)
      (extendMap_lift_comp_π' g (ProjectiveResolution.of M) (ProjectiveResolution.of N)) i)

end

section

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']

/-- Restriction of scalars commutes with the homology of complexes. -/
def restrictHomologyIso (i : ℕ) :
    (ModuleCat.restrictScalars.{u, u, u} (algebraMap R R')).mapHomologicalComplex
        (ComplexShape.down ℕ) ⋙
      HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) i ≅
      HomologicalComplex.homologyFunctor (ModuleCat.{u} R') (ComplexShape.down ℕ) i ⋙
        ModuleCat.restrictScalars.{u, u, u} (algebraMap R R') :=
  DCAG.DerivedCategoryHomology.mapHomologicalComplexHomologyIso
    (ModuleCat.restrictScalars.{u, u, u} (algebraMap R R')) (ComplexShape.down ℕ) i

/-- On the homology of complexes, extension of scalars followed by restriction is the tensor product
with `R'`. -/
def extendRestrictHomologyIso (i : ℕ) :
    ((ModuleCat.extendScalars.{u, u, u} (algebraMap R R')).mapHomologicalComplex
          (ComplexShape.down ℕ) ⋙
        (ModuleCat.restrictScalars.{u, u, u} (algebraMap R R')).mapHomologicalComplex
          (ComplexShape.down ℕ)) ⋙
      HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) i ≅
      (tensorLeft (baseModule (algebraMap R R'))).mapHomologicalComplex (ComplexShape.down ℕ) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) i :=
  Functor.isoWhiskerRight
    (Functor.mapHomologicalComplexCompIso (ModuleCat.extendRestrictIsoTensorLeft (algebraMap R R'))
      (ComplexShape.down ℕ)) _

/-- The `i`-th left derived functor of extension of scalars at `M`, as an `R`-module, is that of the
tensor product with `R'`, by a projective resolution of `M`. -/
def leftDerivedExtendRestrictIsoTorOfResolution {M : ModuleCat.{u} R}
    (P : ProjectiveResolution M) (i : ℕ) :
    (ModuleCat.restrictScalars.{u, u, u} (algebraMap R R')).obj
        (((ModuleCat.extendScalars.{u, u, u} (algebraMap R R')).leftDerived i).obj M) ≅
      ((tensorLeft (baseModule (algebraMap R R'))).leftDerived i).obj M :=
  (ModuleCat.restrictScalars.{u, u, u} (algebraMap R R')).mapIso
      (leftDerivedHomologyIso (ModuleCat.extendScalars.{u, u, u} (algebraMap R R')) P i).symm ≪≫
    (restrictHomologyIso (R := R) (R' := R') i).symm.app
      (((ModuleCat.extendScalars.{u, u, u} (algebraMap R R')).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj P.complex) ≪≫
    (extendRestrictHomologyIso (R := R) (R' := R') i).app P.complex ≪≫
    leftDerivedHomologyIso (tensorLeft (baseModule (algebraMap R R'))) P i

/-- The isomorphism `leftDerivedExtendRestrictIsoTorOfResolution` is natural in `M`, along a
morphism of resolutions that lifts `g`. -/
theorem leftDerivedExtendRestrictIsoTorOfResolution_hom_naturality {M N : ModuleCat.{u} R}
    (g : M ⟶ N) (P : ProjectiveResolution M) (P' : ProjectiveResolution N)
    (φ : P.complex ⟶ P'.complex) (comm : φ.f 0 ≫ P'.π.f 0 = P.π.f 0 ≫ g) (i : ℕ) :
    (ModuleCat.restrictScalars.{u, u, u} (algebraMap R R')).map
          (((ModuleCat.extendScalars.{u, u, u} (algebraMap R R')).leftDerived i).map g) ≫
        (leftDerivedExtendRestrictIsoTorOfResolution P' i).hom =
      (leftDerivedExtendRestrictIsoTorOfResolution P i).hom ≫
        ((tensorLeft (baseModule (algebraMap R R'))).leftDerived i).map g := by
  have k1 : (ModuleCat.restrictScalars.{u, u, u} (algebraMap R R')).map
        (((ModuleCat.extendScalars.{u, u, u} (algebraMap R R')).leftDerived i).map g) ≫
      (ModuleCat.restrictScalars.{u, u, u} (algebraMap R R')).map
        (leftDerivedHomologyIso
          (ModuleCat.extendScalars.{u, u, u} (algebraMap R R')) P' i).inv =
      (ModuleCat.restrictScalars.{u, u, u} (algebraMap R R')).map
        (leftDerivedHomologyIso
          (ModuleCat.extendScalars.{u, u, u} (algebraMap R R')) P i).inv ≫
      (ModuleCat.restrictScalars.{u, u, u} (algebraMap R R')).map
        (((ModuleCat.extendScalars.{u, u, u} (algebraMap R R')).mapHomologicalComplex
          (ComplexShape.down ℕ) ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{u} R')
            (ComplexShape.down ℕ) i).map φ) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    refine congrArg _ ?_
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (leftDerivedHomologyIso_hom_naturality
      (ModuleCat.extendScalars.{u, u, u} (algebraMap R R')) g P P' φ comm i).symm
  have k2 := (restrictHomologyIso (R := R) (R' := R') i).inv.naturality
    (((ModuleCat.extendScalars.{u, u, u} (algebraMap R R')).mapHomologicalComplex
      (ComplexShape.down ℕ)).map φ)
  have k3 := (extendRestrictHomologyIso (R := R) (R' := R') i).hom.naturality φ
  dsimp only [leftDerivedExtendRestrictIsoTorOfResolution, Iso.trans_hom, Functor.mapIso_hom,
    Iso.app_hom, Iso.symm_hom]
  simp only [Category.assoc]
  rw [reassoc_of% k1, reassoc_of% k2, reassoc_of% k3]
  exact congrArg _ <| congrArg _ <| congrArg _
    (leftDerivedHomologyIso_hom_naturality
      (tensorLeft (baseModule (algebraMap R R'))) g P P' φ comm i)

/-- The `i`-th left derived functor of extension of scalars, as a functor to `R`-modules, is
`Torᵢ(R', ·)`. -/
def leftDerivedExtendRestrictIsoTor (i : ℕ) :
    (ModuleCat.extendScalars.{u, u, u} (algebraMap R R')).leftDerived i ⋙
        ModuleCat.restrictScalars.{u, u, u} (algebraMap R R') ≅
      (Tor (ModuleCat.{u} R) i).obj (ModuleCat.of R R') :=
  NatIso.ofComponents
    (fun M ↦ leftDerivedExtendRestrictIsoTorOfResolution (ProjectiveResolution.of M) i)
    (fun {M N} g ↦ leftDerivedExtendRestrictIsoTorOfResolution_hom_naturality g
      (ProjectiveResolution.of M) (ProjectiveResolution.of N)
      (ProjectiveResolution.lift g _ _) (ProjectiveResolution.lift_commutes_zero g _ _) i) ≪≫
    (Tor (ModuleCat.{u} R) i).mapIso (LinearEquiv.toModuleIso
      ({ AddEquiv.refl R' with map_smul' r a := (Algebra.smul_def (R := R) (A := R') r a).symm } :
        baseModule (algebraMap R R') ≃ₗ[R] R'))

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w} (ModuleCat.{u} R')]

/-- The cohomology of `M ⊗ᴸ_R R'` in degree `-i`, as an `R`-module, is `Torᵢ(R', M)`, naturally in
`M`. -/
def derivedExtensionSingleIsoTor (i : ℕ) :
    (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0 ⋙
          (totalDerivedExtensionScalars.{u, u, u, w, w} (algebraMap R R')).functor ⋙
            DerivedCategory.homologyFunctor (ModuleCat.{u} R') (-(i : ℤ))) ⋙
        ModuleCat.restrictScalars.{u, u, u} (algebraMap R R') ≅
      (Tor (ModuleCat.{u} R) i).obj (ModuleCat.of R R') :=
  Functor.isoWhiskerRight
      (derivedExtensionSingleIsoLeftDerived (algebraMap R R') i)
      (ModuleCat.restrictScalars.{u, u, u} (algebraMap R R')) ≪≫
    leftDerivedExtendRestrictIsoTor i

end

end RingTheory.TorIndependence
