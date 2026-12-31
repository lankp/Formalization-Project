/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FibreTensorStalkInstance

import Preliminaries.Categories.Localization.FractionNaturality
import SchemeTheory.CohomologyOfSchemes.FlasqueReductionOfTheCupProductSquare

/-!
# Naturality of the stalks of derived tensor products

The stalk at a point `z` of a scheme `W` of the derived tensor product of two objects `E` and `F` of
`D(𝒪_W)` is the derived tensor product of the stalks ([Stacks, Tag 01CB]).  AxiomMath constructs
this isomorphism, `AlgebraicGeometry.derivedStalkTensorIso`, through chosen K-flat representatives.
This file shows that it is natural in both variables.

## Main results

* `AlgebraicGeometry.derivedStalkTensorIso_hom_naturality`: the naturality.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01CB and 06YU.

## Tags

derived tensor product, stalk
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.SheafOfModules.DerivedTensorStalk

variable {X : TopCat.{u}}
  (R : CategoryTheory.Sheaf.{u, u, u, u + 1} (Opens.grothendieckTopology X) CommRingCat.{u})
  (x : X) [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The stalk functor from the derived category of `R`-modules to the derived category of the
stalk. -/
private noncomputable def stalkD :
    DerivedCategory (DCAG.DerivedTensor.RingedSite.Modules R) ⥤
      DerivedCategory (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u})
        (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R).obj x)) :=
  letI := AlgebraicGeometry.SheafOfModules.stalkFunctor_additive
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
  letI := AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesFiniteLimits
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
  letI := AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
  (AlgebraicGeometry.SheafOfModules.stalkFunctor
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory

/-- The derived tensor product of the stalks, as a bifunctor. -/
private noncomputable def tensorOfStalksD :
    DerivedCategory (DCAG.DerivedTensor.RingedSite.Modules R) ⥤
      DerivedCategory (DCAG.DerivedTensor.RingedSite.Modules R) ⥤
        DerivedCategory (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u})
          (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R).obj x)) :=
  stalkD R x ⋙ stalkDerivedTensor R x ⋙ (Functor.whiskeringLeft _ _ _).obj (stalkD R x)

/-- The stalk of the derived tensor product, as a bifunctor. -/
private noncomputable def stalkOfTensorD :
    DerivedCategory (DCAG.DerivedTensor.RingedSite.Modules R) ⥤
      DerivedCategory (DCAG.DerivedTensor.RingedSite.Modules R) ⥤
        DerivedCategory (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u})
          (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R).obj x)) :=
  (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct R).tensor ⋙
    (Functor.whiskeringRight _ _ _).obj (stalkD R x)

/-- The stalk complex, as a functor. -/
private noncomputable def stalkC :
    CochainComplex (DCAG.DerivedTensor.RingedSite.Modules R) ℤ ⥤
      CochainComplex (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u})
        (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R).obj x)) ℤ :=
  letI := AlgebraicGeometry.SheafOfModules.stalkFunctor_additive
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
  (AlgebraicGeometry.SheafOfModules.stalkFunctor
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapHomologicalComplex
      (ComplexShape.up ℤ)

/-- The stalk on the derived category is computed by the stalk complex. -/
private noncomputable def stalkDQIso :
    DerivedCategory.Q ⋙ stalkD R x ≅ stalkC R x ⋙ DerivedCategory.Q :=
  letI := AlgebraicGeometry.SheafOfModules.stalkFunctor_additive
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
  letI := AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesFiniteLimits
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
  letI := AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
  (AlgebraicGeometry.SheafOfModules.stalkFunctor
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategoryFactors

/-- A family of morphisms that is a composition of natural families and of inverses of natural
families is natural. -/
private theorem naturality_of_factorization {A : Type*} [Category* A]
    {P P' X₁ X₁' X₂ X₂' X₃ X₃' X₄ X₄' X₅ X₅' : A} {u : P ⟶ P'} {w : X₅ ⟶ X₅'}
    {p : P ⟶ X₁} {p' : P' ⟶ X₁'} {c : X₁ ⟶ X₂} {c' : X₁' ⟶ X₂'} {d : X₅ ≅ X₄}
    {d' : X₅' ≅ X₄'} {r : X₄ ≅ X₃} {r' : X₄' ≅ X₃'} {t : X₃ ≅ X₂} {t' : X₃' ≅ X₂'}
    {v : X₁ ⟶ X₁'} {z : X₂ ⟶ X₂'} {y : X₄ ⟶ X₄'} {y' : X₃ ⟶ X₃'}
    (hp : u ≫ p' = p ≫ v) (hc : v ≫ c' = c ≫ z) (hd : w ≫ d'.hom = d.hom ≫ y)
    (hr : y ≫ r'.hom = r.hom ≫ y') (ht : y' ≫ t'.hom = t.hom ≫ z) :
    u ≫ p' ≫ c' ≫ t'.inv ≫ r'.inv ≫ d'.inv = (p ≫ c ≫ t.inv ≫ r.inv ≫ d.inv) ≫ w := by
  rw [← cancel_mono (d'.hom ≫ r'.hom ≫ t'.hom)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% hp, hc, reassoc_of% hd, reassoc_of% hr, ht]
  simp

/-- The isomorphism between the two bifunctors at K-flat complexes. -/
private noncomputable def kFlatIso
    (K L : CochainComplex (DCAG.DerivedTensor.RingedSite.Modules R) ℤ)
    (hK : DCAG.SheafOfModules.KFlat R K) (hL : DCAG.SheafOfModules.KFlat R L) :
    ((tensorOfStalksD R x).obj (DerivedCategory.Q.obj K)).obj (DerivedCategory.Q.obj L) ⟶
      ((stalkOfTensorD R x).obj (DerivedCategory.Q.obj K)).obj (DerivedCategory.Q.obj L) :=
  (derivedTensorStalkIsoOfKFlat R x K L hK hL).hom

private theorem kFlatIso_eq (K L : CochainComplex (DCAG.DerivedTensor.RingedSite.Modules R) ℤ)
    (hK : DCAG.SheafOfModules.KFlat R K) (hL : DCAG.SheafOfModules.KFlat R L) :
    kFlatIso R x K L hK hL =
      (((stalkDerivedTensor R x).map ((stalkDQIso R x).hom.app K)).app _ ≫
        ((stalkDerivedTensor R x).obj _).map ((stalkDQIso R x).hom.app L)) ≫
        ((CochainComplex.DerivedTensor.canonicalDerivedTensorProduct _).comparison _ _
          ((DCAG.SheafOfModules.KFlatStalkCriterion.kFlat_iff_stalkwise R K).1 hK x)
          ((DCAG.SheafOfModules.KFlatStalkCriterion.kFlat_iff_stalkwise R L).1 hL x)).hom ≫
        (DerivedCategory.Q.mapIso
          (DCAG.SheafOfModules.KFlatStalkCriterion.stalkTensorComplexIso R x K L)).inv ≫
        ((stalkDQIso R x).app _).inv ≫
        ((stalkD R x).mapIso ((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
          R).comparison K L hK hL)).inv :=
  (Category.assoc _ _ _).symm

/-- The isomorphism of K-flat complexes is natural for morphisms of complexes. -/
private theorem kFlatIso_naturality
    {K K' L L' : CochainComplex (DCAG.DerivedTensor.RingedSite.Modules R) ℤ}
    (hK : DCAG.SheafOfModules.KFlat R K) (hK' : DCAG.SheafOfModules.KFlat R K')
    (hL : DCAG.SheafOfModules.KFlat R L) (hL' : DCAG.SheafOfModules.KFlat R L')
    (a : K ⟶ K') (b : L ⟶ L') :
    ((tensorOfStalksD R x).map (DerivedCategory.Q.map a)).app (DerivedCategory.Q.obj L) ≫
        ((tensorOfStalksD R x).obj (DerivedCategory.Q.obj K')).map (DerivedCategory.Q.map b) ≫
          kFlatIso R x K' L' hK' hL' =
      kFlatIso R x K L hK hL ≫
        ((stalkOfTensorD R x).map (DerivedCategory.Q.map a)).app (DerivedCategory.Q.obj L) ≫
          ((stalkOfTensorD R x).obj (DerivedCategory.Q.obj K')).map (DerivedCategory.Q.map b) := by
  let c := HomologicalComplex.mapBifunctorMapReg a b
    (DCAG.SheafOfModules.Tensor.sheafTensor R) (ComplexShape.up ℤ)
  refine ((Category.assoc _ _ _).symm.trans congr(_ ≫ $(kFlatIso_eq R x K' L' hK' hL'))).trans
    ((naturality_of_factorization
      (v := ((stalkDerivedTensor R x).map (DerivedCategory.Q.map ((stalkC R x).map a))).app _ ≫
        ((stalkDerivedTensor R x).obj _).map (DerivedCategory.Q.map ((stalkC R x).map b)))
      (y := (stalkD R x).map (DerivedCategory.Q.map c))
      (y' := DerivedCategory.Q.map ((stalkC R x).map c))
      (z := DerivedCategory.Q.map (HomologicalComplex.tensorHom ((stalkC R x).map a)
        ((stalkC R x).map b)))
      ?_ ?_ ?_ ?_ ?_).trans
        congr($((kFlatIso_eq R x K L hK hL).symm) ≫ _))
  · have h₁ := (stalkDQIso R x).hom.naturality a
    have h₂ := (stalkDQIso R x).hom.naturality b
    refine (Functor.map_app_comp_map_comp (stalkDerivedTensor R x) _ _ _ _).trans ?_
    refine Eq.trans ?_ (Functor.map_app_comp_map_comp (stalkDerivedTensor R x) _ _ _ _).symm
    exact congr(((stalkDerivedTensor R x).map $h₁).app _ ≫
      ((stalkDerivedTensor R x).obj _).map $h₂)
  · exact (Category.assoc _ _ _).trans <|
      (CochainComplex.DerivedTensor.canonicalDerivedTensorProduct _).comparison_naturality
        ((stalkC R x).map a) ((stalkC R x).map b) _ _ _ _
  · have h := congr((stalkD R x).map
      $((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct R).comparison_naturality
        a b hK hK' hL hL'))
    simp only [Functor.map_comp] at h
    exact (Category.assoc _ _ _).trans h
  · exact (stalkDQIso R x).hom.naturality c
  · have h := congr(DerivedCategory.Q.map
      $(DCAG.Cohomology.FlasqueReduction.stalkTensorComplexIso_hom_naturality R x a b))
    exact (Functor.map_comp _ _ _).symm.trans (h.trans (Functor.map_comp _ _ _))

/-- The isomorphism between the two bifunctors at all objects. -/
private noncomputable def generalIso
    (E F : DerivedCategory (DCAG.DerivedTensor.RingedSite.Modules R)) :
    ((tensorOfStalksD R x).obj E).obj F ⟶ ((stalkOfTensorD R x).obj E).obj F :=
  (derivedTensorStalkIsoGeneral R x E F).hom

private theorem generalIso_eq
    (E F : DerivedCategory (DCAG.DerivedTensor.RingedSite.Modules R)) :
    generalIso R x E F = ((tensorOfStalksD R x).map (kFlatModelIso R E).inv).app F ≫
      ((tensorOfStalksD R x).obj _).map (kFlatModelIso R F).inv ≫
        kFlatIso R x _ _ (kFlat_kFlatModel R E) (kFlat_kFlatModel R F) ≫
          ((stalkOfTensorD R x).map (kFlatModelIso R E).hom).app _ ≫
            ((stalkOfTensorD R x).obj E).map (kFlatModelIso R F).hom := by
  change _ = _ ≫ _ ≫ _ ≫ (stalkD R x).map _ ≫ (stalkD R x).map _
  rw [← Functor.map_comp]
  rfl

/-- The isomorphism between the two bifunctors is natural. -/
private theorem generalIso_naturality
    {E E' F F' : DerivedCategory (DCAG.DerivedTensor.RingedSite.Modules R)}
    (f : E ⟶ E') (g : F ⟶ F') :
    ((tensorOfStalksD R x).map f).app F ≫ ((tensorOfStalksD R x).obj E').map g ≫
          generalIso R x E' F' =
      generalIso R x E F ≫
        ((stalkOfTensorD R x).map f).app F ≫ ((stalkOfTensorD R x).obj E').map g := by
  rw [generalIso_eq, generalIso_eq]
  refine Functor.naturality_of_representatives DerivedCategory.Q
    (fun K ↦ DCAG.SheafOfModules.KFlat R K) ?_ (kFlatIso R x)
    (kFlatIso_naturality R x) (kFlatModel R) (kFlat_kFlatModel R)
    (kFlatModelIso R) f g
  intro K K' hK hK' f
  obtain ⟨L, s, hs, g, rfl⟩ := DerivedCategory.right_fac f
  obtain ⟨L', q, hL', -, hq, -⟩ :=
    DCAG.SheafOfModules.KFlatResolution.exists_kFlatResolution R L
  have : IsIso (DerivedCategory.Q.map q) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hq
  exact ⟨L', hL', q ≫ s, q ≫ g, by rw [Functor.map_comp]; infer_instance, by simp⟩

/-- The inverse of the isomorphism between the two bifunctors, as a commutative square. -/
private theorem commSq_generalIso_inv
    {E E' F F' : DerivedCategory (DCAG.DerivedTensor.RingedSite.Modules R)}
    (f : E ⟶ E') (g : F ⟶ F') :
    CommSq (derivedTensorStalkIsoGeneral R x E F).inv
      ((stalkD R x).map
        (((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct R).tensor.map f).app F ≫
          ((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct R).tensor.obj E').map g))
      (((tensorOfStalksD R x).map f).app F ≫ ((tensorOfStalksD R x).obj E').map g)
      (derivedTensorStalkIsoGeneral R x E' F').inv := by
  rw [Functor.map_comp]
  exact (CommSq.mk ((Category.assoc _ _ _).trans (generalIso_naturality R x f g)).symm).horiz_inv

end DCAG.SheafOfModules.DerivedTensorStalk

namespace AlgebraicGeometry

variable (W : Scheme.{u}) (z : ↥W)

/-- A morphism of bifunctors is natural for pairs of morphisms. -/
private theorem commSq_app_app {C D : Type*} [Category* C] [Category* D] {G H : C ⥤ C ⥤ D}
    (θ : G ⟶ H) {E E' F F' : C} (f : E ⟶ E') (g : F ⟶ F') :
    CommSq ((θ.app E).app F) ((G.map f).app F ≫ (G.obj E').map g)
      ((H.map f).app F ≫ (H.obj E').map g) ((θ.app E').app F') :=
  ⟨by
    have h := congr(($(θ.naturality f)).app F)
    simp only [NatTrans.comp_app] at h
    rw [← reassoc_of% h, ← NatTrans.naturality, Category.assoc]⟩

/-- A bifunctor carries two natural squares to one. -/
private theorem commSq_map_app {C D : Type*} [Category* C] [Category* D] (B : C ⥤ C ⥤ D)
    {E₁ E₂ E₁' E₂' F₁ F₂ F₁' F₂' : C} {a : E₁ ⟶ E₂} {u : E₁ ⟶ E₁'} {v : E₂ ⟶ E₂'}
    {a' : E₁' ⟶ E₂'} {b : F₁ ⟶ F₂} {s : F₁ ⟶ F₁'} {t : F₂ ⟶ F₂'} {b' : F₁' ⟶ F₂'}
    (h₁ : CommSq a u v a') (h₂ : CommSq b s t b') :
    CommSq ((B.map a).app F₁ ≫ (B.obj E₂).map b) ((B.map u).app F₁ ≫ (B.obj E₁').map s)
      ((B.map v).app F₂ ≫ (B.obj E₂').map t) ((B.map a').app F₁' ≫ (B.obj E₂').map b') :=
  ⟨by simp only [Functor.map_app_comp_map_comp, h₁.w, h₂.w]⟩

/-- **The stalk of a derived tensor product is natural in both factors.**  For morphisms `f` and `g`
of `D(𝒪_W)` the isomorphism `(E ⊗ᴸ F)_z ≅ E_z ⊗ᴸ F_z` ([Stacks, Tag 01CB]) carries the stalk of
`f ⊗ᴸ g` to the derived tensor product of the stalks of `f` and `g`. -/
theorem derivedStalkTensorIso_hom_naturality {E E' F F' : DerivedCategory W.Modules} (f : E ⟶ E')
    (g : F ⟶ F') :
    (derivedStalkFunctor z).map
        (((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct W.sheaf).tensor.map
          f).app F ≫ ((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
            W.sheaf).tensor.obj E').map g) ≫ (derivedStalkTensorIso W z E' F').hom =
      (derivedStalkTensorIso W z E F).hom ≫
        ((localRingDerivedTensor W z).tensor.map ((derivedStalkFunctor z).map f)).app _ ≫
          ((localRingDerivedTensor W z).tensor.obj _).map ((derivedStalkFunctor z).map g) := by
  let _ := DCAG.StalkTensor.commRing_stalk_ringSheaf W.sheaf z
  let e := ringCatStalkRingEquiv z
  let sp := derivedStalkSpellingFunctorIsoAnyModel z
  let S' := (modulesRingCatStalkFunctor z).mapDerivedCategory
  let ρ := (ModuleCat.restrictScalars.{u, u, u} e.symm.toRingHom).mapDerivedCategory
  let β := CochainComplex.DerivedTensor.derivedBifunctorCanonicalTensorIso
    (TopCat.Presheaf.stalk (C := RingCat.{u})
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} W.sheaf).obj z)
  let γ := CochainComplex.DerivedTensor.derivedBifunctorCanonicalTensorIso (W.presheaf.stalk z)
  have s₁ := CommSq.mk (sp.hom.naturality
    (((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct W.sheaf).tensor.map
          f).app F ≫ ((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
            W.sheaf).tensor.obj E').map g)).symm
  have s₂ : CommSq (DCAG.SheafOfModules.DerivedTensorStalk.derivedTensorStalkIsoGeneral
      W.sheaf z E F).inv (S'.map
    (((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct W.sheaf).tensor.map
          f).app F ≫ ((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
            W.sheaf).tensor.obj E').map g))
    ((((CochainComplex.DerivedTensor.canonicalDerivedTensorProduct _).tensor.map (S'.map f)).app _ ≫
      ((CochainComplex.DerivedTensor.canonicalDerivedTensorProduct _).tensor.obj _).map (S'.map g)))
    (DCAG.SheafOfModules.DerivedTensorStalk.derivedTensorStalkIsoGeneral
      W.sheaf z E' F').inv :=
    DCAG.SheafOfModules.DerivedTensorStalk.commSq_generalIso_inv W.sheaf z f g
  have s₃ := commSq_app_app β.inv (S'.map f) (S'.map g)
  have s₄ := commSq_app_app
    (CochainComplex.KFlatBifunctor.restrictScalarsDerivedTensorIso e.symm).hom (S'.map f) (S'.map g)
  have s₅ := commSq_app_app γ.hom (ρ.map (S'.map f)) (ρ.map (S'.map g))
  have s₆ := commSq_map_app (localRingDerivedTensor W z).tensor
    (CommSq.mk (sp.inv.naturality f).symm) (CommSq.mk (sp.inv.naturality g).symm)
  exact (s₁.horiz_comp (((s₂.horiz_comp s₃).map ρ).horiz_comp
    ((CommSq.mk (s₄.w.trans congr($((ρ.map_comp _ _).symm) ≫ _))).horiz_comp
      (s₅.horiz_comp s₆)))).w.symm

end AlgebraicGeometry
