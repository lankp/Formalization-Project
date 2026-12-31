/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/AffinePointwiseRingChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePointwiseRing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkCompositionTails
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TensorBaseChange.SchemeToRing
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsSelfIso

/-!
# The base change map on cohomology under a change of rings

Let `R → A → B`, `R → R' → B` be a square of rings with `B` a localization of `A ⊗_R R'`. The
invertibility of the base change map on cohomology `H^n(K ⊗ᴸ_R R') ⊗_{A ⊗_R R'} B ⟶ H^n(E)` at
`ψ : K ⊗ᴸ_A B ⟶ E` (`RingTheory.TorIndependence.ringBaseChangeCohomologyMap`, [Stacks, Tag 0DJ7])
does not change if `R`, `A`, `R'` are replaced by localizations forming a square with the same `B`,
or if `B` is replaced by an isomorphic ring.

## Main results

* `RingTheory.TorIndependence.isIso_ringBaseChangeCohomologyMap_iff_of_iso`: isomorphic objects.
* `RingTheory.TorIndependence.isIso_ringBaseChangeCohomologyMap_iff_localization`: localized rings.
* `RingTheory.TorIndependence.isIso_ringBaseChangeCohomologyMap_target`: an isomorphic ring `B`.

## References

* [Stacks Project, Tag 0DJ7](https://stacks.math.columbia.edu/tag/0DJ7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct ChangeOfRings
open CochainComplex.DerivedExtensionScalars DCAG.DerivedExtensionScalarsComp

universe u

namespace RingTheory.TorIndependence

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] Algebra.TensorProduct.rightAlgebra

section Transport

variable {R A R' A' : Type u} [CommRing R] [CommRing A] [CommRing R'] [CommRing A']
  [Algebra R A] [Algebra R R'] [Algebra R A'] [Algebra A A'] [Algebra R' A']
  [IsScalarTower R A A'] [IsScalarTower R R' A']

/-- The invertibility of the base change map on cohomology is invariant under isomorphisms of the
source and of the target of `φ : K ⊗ᴸ_A A' ⟶ K'`. -/
theorem isIso_ringBaseChangeCohomologyMap_iff_of_iso {K₁ K₂ : DerivedCategory (ModuleCat.{u} A)}
    {K₁' K₂' : DerivedCategory (ModuleCat.{u} A')} (θ : K₁ ≅ K₂) (ψ : K₁' ≅ K₂')
    (φ₁ : (totalDerivedExtensionScalars.{u, u, u} (algebraMap A A')).functor.obj K₁ ⟶ K₁')
    (φ₂ : (totalDerivedExtensionScalars.{u, u, u} (algebraMap A A')).functor.obj K₂ ⟶ K₂')
    (h : (totalDerivedExtensionScalars.{u, u, u} (algebraMap A A')).functor.map θ.hom ≫ φ₂ =
      φ₁ ≫ ψ.hom) (n : ℤ) :
    IsIso (ringBaseChangeCohomologyMap (R := R) (R' := R') K₁ K₁' φ₁ n) ↔
      IsIso (ringBaseChangeCohomologyMap (R := R) (R' := R') K₂ K₂' φ₂ n) :=
  (isIso_choose_ringBaseChangeCohomologyMap_iff K₁ K₁' φ₁ n).symm.trans
    ((isIso_chosenBaseChangeMap_iff_of_iso θ ψ φ₁ φ₂ h n).trans
      (isIso_choose_ringBaseChangeCohomologyMap_iff K₂ K₂' φ₂ n))

omit [Algebra R A'] [IsScalarTower R A A'] [IsScalarTower R R' A'] in
/-- Every morphism `φ : K ⊗ᴸ_A A' ⟶ K'` is, up to isomorphisms `N ≅ K` with `N` K-flat and `K' ≅ Z`
in the derived categories, the class of a map of complexes `A' ⊗_A N ⟶ Z`. -/
theorem exists_complexDatum (K : DerivedCategory (ModuleCat.{u} A))
    (K' : DerivedCategory (ModuleCat.{u} A'))
    (φ : (totalDerivedExtensionScalars.{u, u, u} (algebraMap A A')).functor.obj K ⟶ K') :
    ∃ (N : CochainComplex (ModuleCat.{u} A) ℤ) (_ : N.KFlat) (e : DerivedCategory.Q.obj N ≅ K)
      (Z : CochainComplex (ModuleCat.{u} A') ℤ) (v : K' ≅ DerivedCategory.Q.obj Z)
      (α : ((ModuleCat.extendScalars (algebraMap A A')).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj N ⟶ Z),
      (totalDerivedExtensionScalars.{u, u, u} (algebraMap A A')).functor.map e.hom ≫ φ ≫ v.hom =
        alphaH A A' N ≫ DerivedCategory.Q.map α := by
  obtain ⟨N, p, hN, -, hp, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u, u}
    (DerivedCategory.Q.objPreimage K)
  have := hp
  let e : DerivedCategory.Q.obj N ≅ K :=
    asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso K
  let T := totalDerivedExtensionScalars.{u, u, u} (algebraMap A A')
  have : IsIso (alphaH A A' N) := T.comparison_isIso_of_kFlat N hN
  obtain ⟨Z, α, s, hs, hf⟩ := DerivedCategory.left_fac (inv (alphaH A A' N) ≫ T.functor.map e.hom ≫
    φ ≫ (DerivedCategory.Q.objObjPreimageIso K').inv)
  refine ⟨N, hN, e, Z, (DerivedCategory.Q.objObjPreimageIso K').symm ≪≫
    asIso (DerivedCategory.Q.map s), α, ?_⟩
  have h2 := congrArg (alphaH A A' N ≫ · ≫ DerivedCategory.Q.map s) hf
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, IsIso.hom_inv_id_assoc] at h2
  exact h2

end Transport

/-- The equation of `exists_complexDatum`, solved for `φ`. -/
theorem map_inv_comp_alphaH_comp_eq {A A' : Type u} [CommRing A] [CommRing A']
    [Algebra A A'] {K : DerivedCategory (ModuleCat.{u} A)}
    {K' : DerivedCategory (ModuleCat.{u} A')}
    (φ : (totalDerivedExtensionScalars.{u, u, u} (algebraMap A A')).functor.obj K ⟶ K')
    {N : CochainComplex (ModuleCat.{u} A) ℤ} (e : DerivedCategory.Q.obj N ≅ K)
    {Z : CochainComplex (ModuleCat.{u} A') ℤ} (v : K' ≅ DerivedCategory.Q.obj Z)
    {α : ((ModuleCat.extendScalars (algebraMap A A')).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj N ⟶ Z}
    (hα : (totalDerivedExtensionScalars.{u, u, u} (algebraMap A A')).functor.map e.hom ≫ φ ≫
      v.hom = alphaH A A' N ≫ DerivedCategory.Q.map α) :
    (totalDerivedExtensionScalars.{u, u, u} (algebraMap A A')).functor.map e.inv ≫
      alphaH A A' N ≫ DerivedCategory.Q.map α = φ ≫ v.hom := by
  rw [← hα, ← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

section Tower

variable (C D E : Type u) [CommRing C] [CommRing D] [CommRing E] [Algebra C D] [Algebra D E]
  [Algebra C E] [IsScalarTower C D E]

/-- Derived extension of scalars along `C → D` and then along `D → E` is derived extension of
scalars along `C → E`. -/
def derivedTowerIso :
    (totalDerivedExtensionScalars.{u, u, u} (algebraMap C D)).functor ⋙
        (totalDerivedExtensionScalars.{u, u, u} (algebraMap D E)).functor ≅
      (totalDerivedExtensionScalars.{u, u, u} (algebraMap C E)).functor :=
  derivedExtensionScalarsCompIso (algebraMap C D) (algebraMap D E) ≪≫
    eqToIso (congrArg (fun ψ ↦ (totalDerivedExtensionScalars.{u, u, u} ψ).functor)
      (IsScalarTower.algebraMap_eq C D E).symm)

/-- The map of complexes `E ⊗_D (D ⊗_C N) ⟶ E ⊗_C N`, `e ⊗ (d ⊗ m) ↦ e d ⊗ m`. -/
def towerComplexMap (N : CochainComplex (ModuleCat.{u} C) ℤ) :
    ((ModuleCat.extendScalars (algebraMap D E)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((ModuleCat.extendScalars (algebraMap C D)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj N) ⟶
      ((ModuleCat.extendScalars (algebraMap C E)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj N :=
  (Functor.mapHomologicalComplexCompIso
      (ModuleCat.extendScalarsComp (algebraMap C D) (algebraMap D E)).symm
      (ComplexShape.up ℤ)).hom.app N ≫
    eqToHom (congrArg (fun ψ ↦ ((ModuleCat.extendScalars ψ).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj N) (IsScalarTower.algebraMap_eq C D E).symm)

omit [Algebra C D] [Algebra D E] [Algebra C E] [IsScalarTower C D E] in
/-- The class in the derived category of the degreewise isomorphism `E ⊗_D (D ⊗_C N) ≅ E ⊗_C N` is
the composition isomorphism `extensionScalarsComplexCompIso`, both read along an equality `φ =
b.comp a` of ring maps. -/
theorem extendScalarsComp_tower_eq {a : C →+* D} {b : D →+* E} {φ : C →+* E} (h : φ = b.comp a)
    (N : CochainComplex (ModuleCat.{u} C) ℤ) :
    DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
      (ModuleCat.extendScalarsComp a b).symm (ComplexShape.up ℤ)).hom.app N ≫
        eqToHom (congrArg (fun ψ ↦ ((ModuleCat.extendScalars ψ).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj N) h.symm)) =
      (extensionScalarsComplexCompIso a b).hom.app N ≫
        eqToHom (congrArg (fun ψ ↦ (extensionOfScalarsComplex.{u, u, u} ψ).obj N) h.symm) := by
  subst h
  exact (congrArg DerivedCategory.Q.map (Category.comp_id _)).trans (Category.comp_id _).symm

omit [Algebra C D] [Algebra D E] [Algebra C E] [IsScalarTower C D E] in
/-- The degreewise isomorphism `E ⊗_D (D ⊗_C N) ≅ E ⊗_C N`, read along an equality `φ = b.comp a` of
ring maps, sends `1 ⊗ (1 ⊗ m)` to `1 ⊗ m`. -/
theorem extendScalarsComp_tower_apply {a : C →+* D} {b : D →+* E} {φ : C →+* E}
    (h : φ = b.comp a) (N : CochainComplex (ModuleCat.{u} C) ℤ) (i : ℤ) (m : N.X i) :
    (((Functor.mapHomologicalComplexCompIso
      (ModuleCat.extendScalarsComp a b).symm (ComplexShape.up ℤ)).hom.app N ≫
        eqToHom (congrArg (fun ψ ↦ ((ModuleCat.extendScalars ψ).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj N) h.symm)).f i).hom
        ((1 : E) ⊗ₜ[D,b] ((1 : D) ⊗ₜ[C,a] m)) = (1 : E) ⊗ₜ[C,φ] m := by
  subst h
  simp only [eqToHom_refl, Category.comp_id]
  change ((ModuleCat.extendScalarsComp a b).inv.app (N.X i)).hom _ = _
  exact (congrArg (fun x ↦ ((ModuleCat.extendScalarsComp a b).inv.app (N.X i)).hom x)
    (ModuleCat.extendScalarsComp_hom_app_one_tmul a b (N.X i) m).symm).trans
    (congrArg (fun f ↦ f.hom ((1 : E) ⊗ₜ[C,b.comp a] m))
      ((ModuleCat.extendScalarsComp a b).hom_inv_id_app (N.X i)))

/-- `towerComplexMap` sends `1 ⊗ (1 ⊗ m)` to `1 ⊗ m`. -/
theorem towerComplexMap_apply (N : CochainComplex (ModuleCat.{u} C) ℤ) (i : ℤ) (m : N.X i) :
    ((towerComplexMap C D E N).f i).hom
        ((1 : E) ⊗ₜ[D,algebraMap D E] ((1 : D) ⊗ₜ[C,algebraMap C D] m)) =
      (1 : E) ⊗ₜ[C,algebraMap C E] m :=
  extendScalarsComp_tower_apply C D E (IsScalarTower.algebraMap_eq C D E) N i m

/-- The comparison maps `alphaH` carry `derivedTowerIso` to `towerComplexMap`. -/
theorem derivedTowerIso_hom_app_alphaH (N : CochainComplex (ModuleCat.{u} C) ℤ) :
    (derivedTowerIso C D E).hom.app (DerivedCategory.Q.obj N) ≫ alphaH C E N =
      (totalDerivedExtensionScalars.{u, u, u} (algebraMap D E)).functor.map (alphaH C D N) ≫
        alphaH D E _ ≫ DerivedCategory.Q.map (towerComplexMap C D E N) := by
  rw [towerComplexMap, extendScalarsComp_tower_eq C D E (IsScalarTower.algebraMap_eq C D E) N]
  exact derivedExtensionScalarsCompIso_eqToIso_comp_comparison (algebraMap C D) (algebraMap D E)
    (algebraMap C E) (IsScalarTower.algebraMap_eq C D E) N

variable {C E}

/-- Let `ψ : K ⊗ᴸ_C E ⟶ L` be the class of `α : E ⊗_C N ⟶ Z` along `e : N ≅ K` and `v : L ≅ Z`. Then
`(K ⊗ᴸ_C D) ⊗ᴸ_D E ≅ K ⊗ᴸ_C E ⟶ L` is the class of `E ⊗_D (D ⊗_C N) ≅ E ⊗_C N ⟶ Z`. -/
private theorem map_comp_alphaH_towerComplexMap_eq {K : DerivedCategory (ModuleCat.{u} C)}
    {L : DerivedCategory (ModuleCat.{u} E)}
    (ψ : (totalDerivedExtensionScalars.{u, u, u} (algebraMap C E)).functor.obj K ⟶ L)
    {N : CochainComplex (ModuleCat.{u} C) ℤ} (e : DerivedCategory.Q.obj N ≅ K)
    {Z : CochainComplex (ModuleCat.{u} E) ℤ} (v : L ≅ DerivedCategory.Q.obj Z)
    {α : ((ModuleCat.extendScalars (algebraMap C E)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj N ⟶ Z}
    (hα : (totalDerivedExtensionScalars.{u, u, u} (algebraMap C E)).functor.map e.hom ≫ ψ ≫
      v.hom = alphaH C E N ≫ DerivedCategory.Q.map α) :
    (totalDerivedExtensionScalars.{u, u, u} (algebraMap D E)).functor.map
        ((totalDerivedExtensionScalars.{u, u, u} (algebraMap C D)).functor.map e.inv ≫
          alphaH C D N) ≫
      alphaH D E _ ≫ DerivedCategory.Q.map (towerComplexMap C D E N ≫ α) =
      ((derivedTowerIso C D E).hom.app K ≫ ψ) ≫ v.hom := by
  let T := (totalDerivedExtensionScalars.{u, u, u} (algebraMap C D)).functor
  let T₁ := (totalDerivedExtensionScalars.{u, u, u} (algebraMap D E)).functor
  have hn : T₁.map (T.map e.hom) ≫ (derivedTowerIso C D E).hom.app K = _ :=
    (derivedTowerIso C D E).hom.naturality e.hom
  have hinv : T₁.map (T.map e.inv) ≫ T₁.map (T.map e.hom) = 𝟙 _ := by
    rw [← T₁.map_comp, ← T.map_comp, Iso.inv_hom_id, T.map_id, T₁.map_id]
  calc T₁.map (T.map e.inv ≫ alphaH C D N) ≫ alphaH D E _ ≫
        DerivedCategory.Q.map (towerComplexMap C D E N ≫ α)
      = T₁.map (T.map e.inv) ≫ ((T₁.map (alphaH C D N) ≫ alphaH D E _ ≫
          DerivedCategory.Q.map (towerComplexMap C D E N)) ≫ DerivedCategory.Q.map α) := by
        rw [T₁.map_comp, DerivedCategory.Q.map_comp]; simp only [Category.assoc]
    _ = T₁.map (T.map e.inv) ≫ (derivedTowerIso C D E).hom.app (DerivedCategory.Q.obj N) ≫
          (totalDerivedExtensionScalars.{u, u, u} (algebraMap C E)).functor.map e.hom ≫
            ψ ≫ v.hom := by
        rw [← derivedTowerIso_hom_app_alphaH C D E N, Category.assoc, ← hα]
    _ = T₁.map (T.map e.inv) ≫ (T₁.map (T.map e.hom) ≫ (derivedTowerIso C D E).hom.app K) ≫
          ψ ≫ v.hom := by
        rw [hn]; simp only [Category.assoc]
    _ = ((derivedTowerIso C D E).hom.app K ≫ ψ) ≫ v.hom := by
        simp only [Category.assoc]; rw [reassoc_of% hinv]

variable (E) in
/-- Let `φ : K ⊗ᴸ_C D ⟶ K'` be the class of `α : D ⊗_C N ⟶ Z` along `e : N ≅ K` and `v : K' ≅ Z`,
and let `E ⊗_D (D ⊗_C N) ⟶ E ⊗_C N` be an isomorphism. Then `K ⊗ᴸ_C E ≅ (K ⊗ᴸ_C D) ⊗ᴸ_D E ⟶ K' ⊗ᴸ_D
E` is the class of `E ⊗_C N ≅ E ⊗_D (D ⊗_C N) ⟶ E ⊗_D Z`. -/
private theorem map_comp_alphaH_inv_towerComplexMap_eq {K : DerivedCategory (ModuleCat.{u} C)}
    {K' : DerivedCategory (ModuleCat.{u} D)}
    (φ : (totalDerivedExtensionScalars.{u, u, u} (algebraMap C D)).functor.obj K ⟶ K')
    {N : CochainComplex (ModuleCat.{u} C) ℤ} (e : DerivedCategory.Q.obj N ≅ K)
    {Z : CochainComplex (ModuleCat.{u} D) ℤ} (v : K' ≅ DerivedCategory.Q.obj Z)
    {α : ((ModuleCat.extendScalars (algebraMap C D)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj N ⟶ Z}
    (hα : (totalDerivedExtensionScalars.{u, u, u} (algebraMap C D)).functor.map e.hom ≫ φ ≫
      v.hom = alphaH C D N ≫ DerivedCategory.Q.map α) [IsIso (towerComplexMap C D E N)] :
    (totalDerivedExtensionScalars.{u, u, u} (algebraMap C E)).functor.map e.inv ≫
      alphaH C E N ≫ DerivedCategory.Q.map (inv (towerComplexMap C D E N) ≫
        ((ModuleCat.extendScalars (algebraMap D E)).mapHomologicalComplex
          (ComplexShape.up ℤ)).map α) =
      ((derivedTowerIso C D E).inv.app K ≫
        (totalDerivedExtensionScalars.{u, u, u} (algebraMap D E)).functor.map φ) ≫
        (totalDerivedExtensionScalars.{u, u, u} (algebraMap D E)).functor.map v.hom ≫
          alphaH D E Z := by
  let T := (totalDerivedExtensionScalars.{u, u, u} (algebraMap C D)).functor
  let Tτ := (totalDerivedExtensionScalars.{u, u, u} (algebraMap D E)).functor
  let αE := ((ModuleCat.extendScalars (algebraMap D E)).mapHomologicalComplex
    (ComplexShape.up ℤ)).map α
  have hc : Tτ.map (DerivedCategory.Q.map α) ≫ alphaH D E Z =
      alphaH D E _ ≫ DerivedCategory.Q.map αE :=
    (totalDerivedExtensionScalars.{u, u, u} (algebraMap D E)).comparison.naturality α
  have hm : Tτ.map φ ≫ Tτ.map v.hom = Tτ.map (T.map e.inv) ≫ Tτ.map (alphaH C D N) ≫
      Tτ.map (DerivedCategory.Q.map α) := by
    rw [← Tτ.map_comp, ← map_inv_comp_alphaH_comp_eq φ e v hα, Tτ.map_comp, Tτ.map_comp]
  have hn' : (totalDerivedExtensionScalars.{u, u, u} (algebraMap C E)).functor.map e.inv ≫
      (derivedTowerIso C D E).inv.app (DerivedCategory.Q.obj N) =
      (derivedTowerIso C D E).inv.app K ≫ Tτ.map (T.map e.inv) :=
    (derivedTowerIso C D E).inv.naturality e.inv
  have ht : alphaH C E N = (derivedTowerIso C D E).inv.app (DerivedCategory.Q.obj N) ≫
      Tτ.map (alphaH C D N) ≫ alphaH D E _ ≫ DerivedCategory.Q.map (towerComplexMap C D E N) := by
    rw [← derivedTowerIso_hom_app_alphaH C D E N, Iso.inv_hom_id_app_assoc]
  rw [DerivedCategory.Q.map_comp, CategoryTheory.Functor.map_inv, ht]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  rw [reassoc_of% hn', ← hc, reassoc_of% hm]

end Tower

section Localization

variable {R A R' B R₁ A₁ R'₁ : Type u} [CommRing R] [CommRing A] [CommRing R'] [CommRing B]
  [CommRing R₁] [CommRing A₁] [CommRing R'₁]
  [Algebra R A] [Algebra R R'] [Algebra R B] [Algebra A B] [Algebra R' B]
  [IsScalarTower R A B] [IsScalarTower R R' B]
  [Algebra R₁ A₁] [Algebra R₁ R'₁] [Algebra R₁ B] [Algebra A₁ B] [Algebra R'₁ B]
  [IsScalarTower R₁ A₁ B] [IsScalarTower R₁ R'₁ B]
  [Algebra R R₁] [Algebra A A₁] [Algebra R' R'₁] [Algebra R A₁] [Algebra R R'₁]
  [IsScalarTower R A A₁] [IsScalarTower R R₁ A₁] [IsScalarTower A A₁ B] [IsScalarTower R' R'₁ B]
  [IsScalarTower R R₁ R'₁] [IsScalarTower R R' R'₁]

/-- Let `R₁`, `A₁`, `R'₁` be localizations of `R`, `A`, `R'` forming with `B` a second square, and
let `B` be a localization both of `A ⊗_R R'` and of `A₁ ⊗_{R₁} R'₁`. For `ψ : K ⊗ᴸ_A B ⟶ E`, the
base change map on cohomology of the first square at `ψ` is invertible in degree `n` if and only if
that of the second square at `(K ⊗ᴸ_A A₁) ⊗ᴸ_{A₁} B ≅ K ⊗ᴸ_A B ⟶ E` is. -/
theorem isIso_ringBaseChangeCohomologyMap_iff_localization
    (U : Submonoid R) [IsLocalization U R₁] (W : Submonoid A) [IsLocalization W A₁]
    (V : Submonoid R') [IsLocalization V R'₁]
    (hloc : letI := (baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := B)).toAlgebra
      ∃ S : Submonoid (A ⊗[R] R'), IsLocalization S B)
    (hloc₁ : letI := (baseChangeTensorRingMap (R := R₁) (A := A₁) (R' := R'₁) (A' := B)).toAlgebra
      ∃ S : Submonoid (A₁ ⊗[R₁] R'₁), IsLocalization S B)
    (K : DerivedCategory (ModuleCat.{u} A)) (E : DerivedCategory (ModuleCat.{u} B))
    (ψ : (totalDerivedExtensionScalars.{u, u, u} (algebraMap A B)).functor.obj K ⟶ E) (n : ℤ) :
    IsIso (ringBaseChangeCohomologyMap (R := R) (R' := R') K E ψ n) ↔
      IsIso (ringBaseChangeCohomologyMap (R := R₁) (R' := R'₁)
        ((totalDerivedExtensionScalars.{u, u, u} (algebraMap A A₁)).functor.obj K) E
        ((derivedTowerIso A A₁ B).hom.app K ≫ ψ) n) := by
  obtain ⟨N, hN, e, Z, v, α, hα⟩ := exists_complexDatum K E ψ
  let T := totalDerivedExtensionScalars.{u, u, u} (algebraMap A A₁)
  have : IsIso (alphaH A A₁ N) := T.comparison_isIso_of_kFlat N hN
  let N₁ := ((ModuleCat.extendScalars (algebraMap A A₁)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj N
  let α₁ := towerComplexMap A A₁ B N ≫ α
  have h1 : IsIso (ringBaseChangeCohomologyMap (R := R) (R' := R') K E ψ n) ↔
      IsIso (ringBaseChangeCohomologyMap (R := R) (R' := R') (DerivedCategory.Q.obj N)
        (DerivedCategory.Q.obj Z) (alphaH A B N ≫ DerivedCategory.Q.map α) n) := by
    exact isIso_ringBaseChangeCohomologyMap_iff_of_iso e.symm v ψ _
      (map_inv_comp_alphaH_comp_eq ψ e v hα) n
  have h2 : IsIso (ringBaseChangeCohomologyMap (R := R₁) (R' := R'₁) (T.functor.obj K) E
        ((derivedTowerIso A A₁ B).hom.app K ≫ ψ) n) ↔
      IsIso (ringBaseChangeCohomologyMap (R := R₁) (R' := R'₁) (DerivedCategory.Q.obj N₁)
        (DerivedCategory.Q.obj Z) (alphaH A₁ B N₁ ≫ DerivedCategory.Q.map α₁) n) := by
    refine isIso_ringBaseChangeCohomologyMap_iff_of_iso (R := R₁) (R' := R'₁) (A := A₁) (A' := B)
      (T.functor.mapIso e.symm ≪≫ asIso (alphaH A A₁ N)) v
      ((derivedTowerIso A A₁ B).hom.app K ≫ ψ) (alphaH A₁ B N₁ ≫ DerivedCategory.Q.map α₁) ?_ n
    simpa only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_hom] using
      map_comp_alphaH_towerComplexMap_eq A₁ ψ e v hα
  obtain ⟨R₀, _, _, _, _, _, F, ε, hsurj, hF, hε⟩ := exists_flat_surjective_kFlat_resolution R R'
  let eN : ((baseChangeFunctor A A₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj N ≅ N₁ :=
    (NatIso.mapHomologicalComplex (baseChangeIsoExtendScalars A A₁) (ComplexShape.up ℤ)).app N
  have hα₁ : ∀ i (m : N.X i), (α₁.f i).hom ((1 : B) ⊗ₜ[A₁,algebraMap A₁ B]
      (eN.hom.f i).hom ((1 : A₁) ⊗ₜ[A] m)) = (α.f i).hom ((1 : B) ⊗ₜ[A,algebraMap A B] m) :=
    fun i m ↦ congrArg (α.f i).hom (towerComplexMap_apply A A₁ B N i m)
  exact h1.trans ((isIso_ringBaseChangeCohomologyMap_iff_isLocalizedModule_units ε hF n hloc hsurj
    N Z α).trans ((isIso_local_iff_isLocalizedModule_modelKappa U W V hsurj ε hF hloc₁ eN α α₁ hα₁
      n).symm.trans h2.symm))

end Localization

section Target

variable {R A R' A' A'₂ : Type u} [CommRing R] [CommRing A] [CommRing R'] [CommRing A']
  [CommRing A'₂]
  [Algebra R A] [Algebra R R'] [Algebra R A'] [Algebra A A'] [Algebra R' A']
  [IsScalarTower R A A'] [IsScalarTower R R' A']
  [Algebra A' A'₂] [Algebra A A'₂] [Algebra R' A'₂] [Algebra R A'₂]
  [IsScalarTower A A' A'₂] [IsScalarTower R' A' A'₂] [IsScalarTower R A A'₂]
  [IsScalarTower R R' A'₂]

omit [Algebra R A'] [IsScalarTower R A A'] [IsScalarTower R R' A'] [Algebra R A'₂]
  [IsScalarTower R A A'₂] [IsScalarTower R R' A'₂] in
/-- Along an isomorphism of rings `A' → A'₂` the unit `Z ⟶ A'₂ ⊗_{A'} Z` is an isomorphism. -/
theorem isIso_extendScalars_unit (hτ : Function.Bijective (algebraMap A' A'₂))
    (Z : CochainComplex (ModuleCat.{u} A') ℤ) :
    IsIso ((Adjunction.mapHomologicalComplexAdjunction
      (ModuleCat.extendRestrictScalarsAdj (algebraMap A' A'₂))
        (ComplexShape.up ℤ)).unit.app Z) := by
  let e := RingEquiv.ofBijective (algebraMap A' A'₂) hτ
  have : (ModuleCat.restrictScalars (algebraMap A' A'₂)).IsEquivalence :=
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).isEquivalence_functor
  have : ∀ i, IsIso (((Adjunction.mapHomologicalComplexAdjunction
      (ModuleCat.extendRestrictScalarsAdj (algebraMap A' A'₂)) (ComplexShape.up ℤ)).unit.app Z).f
        i) := fun i ↦
    (ModuleCat.extendRestrictScalarsAdj (algebraMap A' A'₂)).isIso_unit_app_of_iso
      ((ModuleCat.restrictScalars (algebraMap A' A'₂)).objObjPreimageIso (Z.X i)).symm
  exact HomologicalComplex.Hom.isIso_of_components _

/-- A ring isomorphic over `A ⊗_R R'` to a localization of `A ⊗_R R'` is a localization of it. -/
theorem exists_isLocalization_of_bijective (hτ : Function.Bijective (algebraMap A' A'₂))
    (hloc : letI := (baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A')).toAlgebra
      ∃ S : Submonoid (A ⊗[R] R'), IsLocalization S A') :
    letI := (baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A'₂)).toAlgebra
    ∃ S : Submonoid (A ⊗[R] R'), IsLocalization S A'₂ := by
  let := (baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A')).toAlgebra
  obtain ⟨S, hS⟩ := hloc
  let := (baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A'₂)).toAlgebra
  refine ⟨S, ?_⟩
  let eτ := RingEquiv.ofBijective (algebraMap A' A'₂) hτ
  have hk : ∀ x, eτ (algebraMap (A ⊗[R] R') A' x) = algebraMap (A ⊗[R] R') A'₂ x := fun x ↦
    (RingHom.congr_fun (baseChangeTensorRingMap_comp_algebraMap (R := R) (A := A) (R' := R')
      (A' := A') A'₂) x).symm
  exact IsLocalization.isLocalization_of_algEquiv S (AlgEquiv.ofRingEquiv (f := eτ) hk)

/-- The map `A'₂ ⊗_A N ≅ A'₂ ⊗_{A'} (A' ⊗_A N) ⟶ A'₂ ⊗_{A'} Z` defined by `α : A' ⊗_A N ⟶ Z` sends
`1 ⊗ m` to `1 ⊗ α(1 ⊗ m)`. -/
private theorem inv_towerComplexMap_comp_map_apply {A A' : Type u} [CommRing A] [CommRing A']
    (A'₂ : Type u) [CommRing A'₂] [Algebra A A'] [Algebra A' A'₂] [Algebra A A'₂]
    [IsScalarTower A A' A'₂] {N : CochainComplex (ModuleCat.{u} A) ℤ}
    {Z : CochainComplex (ModuleCat.{u} A') ℤ} [IsIso (towerComplexMap A A' A'₂ N)]
    (α : ((ModuleCat.extendScalars (algebraMap A A')).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj N ⟶ Z) (i : ℤ) (m : N.X i) :
    ((inv (towerComplexMap A A' A'₂ N) ≫ ((ModuleCat.extendScalars
      (algebraMap A' A'₂)).mapHomologicalComplex (ComplexShape.up ℤ)).map α).f i).hom
        ((1 : A'₂) ⊗ₜ[A,algebraMap A A'₂] m) =
      (((Adjunction.mapHomologicalComplexAdjunction
        (ModuleCat.extendRestrictScalarsAdj (algebraMap A' A'₂)) (ComplexShape.up ℤ)).unit.app
          Z).f i).hom ((α.f i).hom ((1 : A') ⊗ₜ[A,algebraMap A A'] m)) := by
  have hinv : ((inv (towerComplexMap A A' A'₂ N)).f i).hom
      ((1 : A'₂) ⊗ₜ[A,algebraMap A A'₂] m) =
      (1 : A'₂) ⊗ₜ[A',algebraMap A' A'₂] (show (ModuleCat.extendScalars (algebraMap A A')).obj
        (N.X i) from (1 : A') ⊗ₜ[A,algebraMap A A'] m) :=
    (congrArg (fun x ↦ ((inv (towerComplexMap A A' A'₂ N)).f i).hom x)
      (towerComplexMap_apply A A' A'₂ N i m).symm).trans
      (congrArg (fun g ↦ (g.f i).hom ((1 : A'₂) ⊗ₜ[A',algebraMap A' A'₂]
        (show (ModuleCat.extendScalars (algebraMap A A')).obj (N.X i) from
          (1 : A') ⊗ₜ[A,algebraMap A A'] m))) (IsIso.hom_inv_id (towerComplexMap A A' A'₂ N)))
  exact (congrArg (fun x ↦ ((((ModuleCat.extendScalars (algebraMap A' A'₂)).mapHomologicalComplex
    (ComplexShape.up ℤ)).map α).f i).hom x) hinv).trans
    (ModuleCat.ExtendScalars.map_tmul _ (α.f i) 1 _)

section Model

variable {R₀ : Type u} [CommRing R₀] [Algebra R R₀] [Algebra R₀ R'] [IsScalarTower R R₀ R']

/-- If `A' → A'₂` is bijective, the same elements of `A ⊗_R R₀` become units in `A'` and in
`A'₂`. -/
private theorem unitsComap_modelRingMap_eq (hτ : Function.Bijective (algebraMap A' A'₂)) :
    IsLocalizedModule.unitsComap (modelRingMap R A R' A'₂ R₀) =
      IsLocalizedModule.unitsComap (modelRingMap R A R' A' R₀) := by
  ext b
  change IsUnit (modelRingMap R A R' A'₂ R₀ b) ↔ IsUnit (modelRingMap R A R' A' R₀ b)
  rw [modelRingMap_apply_of_algebra (R := R) (A := A) (R' := R') (A' := A') (R₀ := R₀) A'₂ b]
  exact MulEquiv.isUnit_map (RingEquiv.ofBijective (algebraMap A' A'₂) hτ).toMulEquiv

variable (A'₂) in
/-- The map of complexes over `A ⊗_R R₀` underlying an isomorphism of complexes over `A'` is an
isomorphism. -/
private theorem isIso_modelTargetMap {Z : CochainComplex (ModuleCat.{u} A') ℤ}
    {Z₂ : CochainComplex (ModuleCat.{u} A'₂) ℤ}
    (ζ : Z ⟶ ((ModuleCat.restrictScalars (algebraMap A' A'₂)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj Z₂) [IsIso ζ] :
    IsIso (modelTargetMap (R := R) (A := A) (R' := R') (A' := A') (R₀ := R₀) A'₂ Z Z₂ ζ) := by
  have : ∀ i, IsIso ((modelTargetMap (R := R) (A := A) (R' := R') (A' := A') (R₀ := R₀) A'₂ Z Z₂
      ζ).f i) := fun i ↦ by
    have : IsIso (ζ.f i) := inferInstanceAs (IsIso ((HomologicalComplex.eval _ _ i).map ζ))
    exact (ConcreteCategory.isIso_iff_bijective _).2
      (ConcreteCategory.bijective_of_isIso (ζ.f i))
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Let `A' → A'₂` be bijective and let `ζ : Z ⟶ Z₂` be an isomorphism over it carrying
`α : A' ⊗_A N ⟶ Z` to `α₂ : A'₂ ⊗_A N ⟶ Z₂`. The cohomology of the model map at `α₂` is a
localization at the elements that become units in `A'₂` if and only if that at `α` is one at the
elements that become units in `A'`. -/
private theorem isLocalizedModule_modelKappa_algebra_iff
    (hτ : Function.Bijective (algebraMap A' A'₂)) {F : CochainComplex (ModuleCat.{u} R₀) ℤ}
    (ε : F ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} R₀) 0).obj (ModuleCat.of R₀ R'))
    {N : CochainComplex (ModuleCat.{u} A) ℤ} {Z : CochainComplex (ModuleCat.{u} A') ℤ}
    {Z₂ : CochainComplex (ModuleCat.{u} A'₂) ℤ}
    (α : ((ModuleCat.extendScalars (algebraMap A A')).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj N ⟶ Z)
    (ζ : Z ⟶ ((ModuleCat.restrictScalars (algebraMap A' A'₂)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj Z₂) [IsIso ζ]
    (α₂ : ((ModuleCat.extendScalars (algebraMap A A'₂)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj N ⟶ Z₂)
    (hα : ∀ i (m : N.X i), (α₂.f i).hom ((1 : A'₂) ⊗ₜ[A,algebraMap A A'₂] m) =
      (ζ.f i).hom ((α.f i).hom ((1 : A') ⊗ₜ[A,algebraMap A A'] m))) (n : ℤ) :
    IsLocalizedModule (IsLocalizedModule.unitsComap (modelRingMap R A R' A'₂ R₀))
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} (A ⊗[R] R₀)) n).map (DerivedCategory.Q.map
        (modelKappa (R := R) (A := A) (R' := R') (A' := A'₂) (R₀ := R₀) ε N Z₂ α₂))).hom ↔
    IsLocalizedModule (IsLocalizedModule.unitsComap (modelRingMap R A R' A' R₀))
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} (A ⊗[R] R₀)) n).map (DerivedCategory.Q.map
        (modelKappa (R := R) (A := A) (R' := R') (A' := A') (R₀ := R₀) ε N Z α))).hom := by
  have := isIso_modelTargetMap (R := R) (A := A) (R' := R') (R₀ := R₀) A'₂ ζ
  rw [unitsComap_modelRingMap_eq hτ, modelKappa_algebra_eq (R := R) (A := A) (R' := R')
    (A' := A') (R₀ := R₀) ε A'₂ N Z α Z₂ ζ α₂ hα, DerivedCategory.Q.map_comp,
    CategoryTheory.Functor.map_comp, ModuleCat.hom_comp]
  exact IsLocalizedModule.comp_iff_of_bijective_left _ _
    (ConcreteCategory.bijective_of_isIso _)

end Model

/-- Let `A' → A'₂` be bijective and `A'` a localization of `A ⊗_R R'`. If the base change map on
cohomology at the class of a map of complexes `α : A' ⊗_A N ⟶ Z` is invertible in degree `n`, so is
that of the square with `A'₂` at the class of `A'₂ ⊗_A N ≅ A'₂ ⊗_{A'} (A' ⊗_A N) ⟶ A'₂ ⊗_{A'} Z`. -/
private theorem isIso_ringBaseChangeCohomologyMap_target_complex
    (hτ : Function.Bijective (algebraMap A' A'₂))
    (hloc : letI := (baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A')).toAlgebra
      ∃ S : Submonoid (A ⊗[R] R'), IsLocalization S A')
    {N : CochainComplex (ModuleCat.{u} A) ℤ} {Z : CochainComplex (ModuleCat.{u} A') ℤ}
    [IsIso (towerComplexMap A A' A'₂ N)]
    (α : ((ModuleCat.extendScalars (algebraMap A A')).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj N ⟶ Z) (n : ℤ)
    (h : IsIso (ringBaseChangeCohomologyMap (R := R) (R' := R') (DerivedCategory.Q.obj N)
      (DerivedCategory.Q.obj Z) (alphaH A A' N ≫ DerivedCategory.Q.map α) n)) :
    IsIso (ringBaseChangeCohomologyMap (R := R) (R' := R') (A' := A'₂) (DerivedCategory.Q.obj N)
      (DerivedCategory.Q.obj (((ModuleCat.extendScalars (algebraMap A' A'₂)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Z))
      (alphaH A A'₂ N ≫ DerivedCategory.Q.map (inv (towerComplexMap A A' A'₂ N) ≫
        ((ModuleCat.extendScalars (algebraMap A' A'₂)).mapHomologicalComplex
          (ComplexShape.up ℤ)).map α)) n) := by
  have hloc₂ := exists_isLocalization_of_bijective (R := R) (A := A) (R' := R') (A' := A') hτ hloc
  obtain ⟨R₀, _, _, _, _, _, F, ε, hsurj, hF, hε⟩ := exists_flat_surjective_kFlat_resolution R R'
  have : IsIso ((Adjunction.mapHomologicalComplexAdjunction (ModuleCat.extendRestrictScalarsAdj
    (algebraMap A' A'₂)) (ComplexShape.up ℤ)).unit.app Z) := isIso_extendScalars_unit hτ Z
  exact (isIso_ringBaseChangeCohomologyMap_iff_isLocalizedModule_units ε hF n hloc₂ hsurj
    N _ _).2 ((isLocalizedModule_modelKappa_algebra_iff hτ ε α _ _
      (inv_towerComplexMap_comp_map_apply (A := A) A'₂ α) n).2
      ((isIso_ringBaseChangeCohomologyMap_iff_isLocalizedModule_units ε hF n hloc hsurj N Z α).1 h))

/-- Let `A' → A'₂` be bijective and `A'` a localization of `A ⊗_R R'`. If the base change map on
cohomology at `φ : K ⊗ᴸ_A A' ⟶ K'` is invertible in degree `n`, so is that of the square
`R → A → A'₂`, `R → R' → A'₂` at `K ⊗ᴸ_A A'₂ ≅ (K ⊗ᴸ_A A') ⊗ᴸ_{A'} A'₂ ⟶ K' ⊗ᴸ_{A'} A'₂`. -/
theorem isIso_ringBaseChangeCohomologyMap_target (hτ : Function.Bijective (algebraMap A' A'₂))
    (hloc : letI := (baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A')).toAlgebra
      ∃ S : Submonoid (A ⊗[R] R'), IsLocalization S A')
    (K : DerivedCategory (ModuleCat.{u} A)) (K' : DerivedCategory (ModuleCat.{u} A'))
    (φ : (totalDerivedExtensionScalars.{u, u, u} (algebraMap A A')).functor.obj K ⟶ K') (n : ℤ)
    (hφ : IsIso (ringBaseChangeCohomologyMap (R := R) (R' := R') K K' φ n)) :
    IsIso (ringBaseChangeCohomologyMap (R := R) (R' := R') (A' := A'₂) K
      ((totalDerivedExtensionScalars.{u, u, u} (algebraMap A' A'₂)).functor.obj K')
      ((derivedTowerIso A A' A'₂).inv.app K ≫
        (totalDerivedExtensionScalars.{u, u, u} (algebraMap A' A'₂)).functor.map φ) n) := by
  obtain ⟨N, hN, e, Z, v, α, hα⟩ := exists_complexDatum K K' φ
  let Tτ := totalDerivedExtensionScalars.{u, u, u} (algebraMap A' A'₂)
  have : IsIso Tτ.comparison :=
    isIso_comparison_of_ringEquiv (RingEquiv.ofBijective (algebraMap A' A'₂) hτ)
  have : IsIso (alphaH A' A'₂ Z) := inferInstanceAs (IsIso (Tτ.comparison.app Z))
  let Z₂ := ((ModuleCat.extendScalars (algebraMap A' A'₂)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj Z
  let τN := towerComplexMap A A' A'₂ N
  have : IsIso τN := by
    dsimp only [τN, towerComplexMap]
    infer_instance
  let α₂ := inv τN ≫ ((ModuleCat.extendScalars (algebraMap A' A'₂)).mapHomologicalComplex
    (ComplexShape.up ℤ)).map α
  have h2 : IsIso (ringBaseChangeCohomologyMap (R := R) (R' := R') (A' := A'₂) K
        (Tτ.functor.obj K') ((derivedTowerIso A A' A'₂).inv.app K ≫ Tτ.functor.map φ) n) ↔
      IsIso (ringBaseChangeCohomologyMap (R := R) (R' := R') (A' := A'₂) (DerivedCategory.Q.obj N)
        (DerivedCategory.Q.obj Z₂) (alphaH A A'₂ N ≫ DerivedCategory.Q.map α₂) n) := by
    refine isIso_ringBaseChangeCohomologyMap_iff_of_iso (R := R) (R' := R') (A := A) (A' := A'₂)
      e.symm (Tτ.functor.mapIso v ≪≫ asIso (alphaH A' A'₂ Z))
      ((derivedTowerIso A A' A'₂).inv.app K ≫ Tτ.functor.map φ)
      (alphaH A A'₂ N ≫ DerivedCategory.Q.map α₂) ?_ n
    simpa only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_hom] using
      map_comp_alphaH_inv_towerComplexMap_eq A' A'₂ φ e v hα
  exact h2.2 (isIso_ringBaseChangeCohomologyMap_target_complex hτ hloc α n
    ((isIso_ringBaseChangeCohomologyMap_iff_of_iso e.symm v φ _
      (map_inv_comp_alphaH_comp_eq φ e v hα) n).1 hφ))

end Target

/-- A bijective ring map is the localization at the trivial submonoid. -/
theorem isLocalization_bot_of_bijective {C D : Type u} [CommRing C] [CommRing D] [Algebra C D]
    (h : Function.Bijective (algebraMap C D)) : IsLocalization (⊥ : Submonoid C) D :=
  IsLocalization.of_le_isUnit_of_bijective (fun _ ⟨y, hy, hxy⟩ ↦ by
    rw [← hxy, Submonoid.mem_bot.1 hy, map_one]
    exact isUnit_one) h

end RingTheory.TorIndependence
