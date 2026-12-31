/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedExtensionLocalizationComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Localization.BaseChange
public import Preliminaries.DerivedCategories.DerivedCategory.ExactDerivedHomologyComposition
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.DerivedCategories.ShortComplex.MapHomologyComp
public import Preliminaries.MoreOnAlgebra.Tor.DerivedBaseChangeComparison
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp
public import Preliminaries.MoreOnAlgebra.Tor.FlatDerivedExtensionScalars

/-!
# Cohomology of derived extension of scalars along a flat ring homomorphism

For a flat homomorphism `f : R →+* T` extension of scalars is exact, so derived extension of scalars
commutes with cohomology: `Hⁿ(K ⊗ᴸ_R T) ≅ T ⊗_R Hⁿ(K)`. The isomorphism carries the image of `z ∈
Hⁿ(K)` under the unit `K ⟶ K ⊗ᴸ_R T` to `1 ⊗ z`.

## Main definitions

* `RingTheory.TorIndependence.flatDerivedHomologyIso`.

## Main results

* `RingTheory.TorIndependence.homology_derivedUnit_comp_flatDerivedHomologyIso_hom`
* `RingTheory.TorIndependence.flatDerivedHomologyIso_inv_app_one_tmul`

## References

* [Stacks Project, Tag 065Z](https://stacks.math.columbia.edu/tag/065Z)
* [Stacks Project, Tag 06Y5](https://stacks.math.columbia.edu/tag/06Y5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Functor
open CochainComplex.DerivedExtensionScalars
open scoped ChangeOfRings

universe u w v₁ v₂ u₁ u₂ t

namespace RingTheory.TorIndependence

section Degreewise

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- For an adjunction `L ⊣ R'` of exact functors, the homology of the degreewise unit `K ⟶ R'(L(K))`
is the unit at the homology of `K`. -/
private lemma mapHomologicalComplexHomologyIso_unit_comp (L : C ⥤ D) (R' : D ⥤ C)
    [L.Additive] [R'.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [PreservesFiniteLimits R'] [PreservesFiniteColimits R']
    (adj : L ⊣ R') {ι : Type t} (c : ComplexShape ι) (i : ι)
    (K : HomologicalComplex C c) :
    (HomologicalComplex.homologyFunctor C c i).map
          ((NatTrans.mapHomologicalComplex adj.unit c).app K) ≫
        (R'.mapHomologicalComplexHomologyIso c i).hom.app
            ((L.mapHomologicalComplex c).obj K) ≫
          R'.map ((L.mapHomologicalComplexHomologyIso c i).hom.app K) =
      adj.unit.app ((HomologicalComplex.homologyFunctor C c i).obj K) := by
  have : (L ⋙ R').PreservesHomology := Functor.preservesHomology_comp L R'
  set S := (HomologicalComplex.shortComplexFunctor C c i).obj K
  have hid : (S.mapHomologyIso (𝟭 C)).hom = CategoryStruct.id S.homology :=
    ((cancel_epi (S.mapHomologyIso (𝟭 C)).hom).mp ((Category.comp_id _).trans
      (ShortComplex.mapHomologyIso_comp_hom S (𝟭 C) (𝟭 C)))).symm
  have key : ShortComplex.homologyMap (S.mapNatTrans adj.unit) =
      (S.mapHomologyIso (𝟭 C)).hom ≫ adj.unit.app S.homology ≫
        (S.mapHomologyIso (L ⋙ R')).inv :=
    ShortComplex.homologyMap_mapNatTrans S adj.unit
  have hcomp : (S.mapHomologyIso (L ⋙ R')).hom =
      ((S.map L).mapHomologyIso R').hom ≫ R'.map (S.mapHomologyIso L).hom :=
    ShortComplex.mapHomologyIso_comp_hom S L R'
  have hgoal : ShortComplex.homologyMap (S.mapNatTrans adj.unit) ≫
      (S.mapHomologyIso (L ⋙ R')).hom = adj.unit.app S.homology := by
    rw [key, hid]
    simp
  rw [hcomp] at hgoal
  exact hgoal

end Degreewise

section QLevel

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
  [HasDerivedCategory.{w} C₁] [HasDerivedCategory.{w} C₂]

/-- The isomorphism between the cohomology of `F K` and `F` of the cohomology of `K`, at the image
of a complex, is the one for complexes. -/
private lemma mapDerivedCategoryHomologyIso_factors_inv_comp
    (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (n : ℤ) (K : CochainComplex C₁ ℤ) :
    (DerivedCategory.homologyFunctor C₂ n).map (F.mapDerivedCategoryFactors.inv.app K) ≫
        (F.mapDerivedCategoryHomologyIso n).hom.app (DerivedCategory.Q.obj K) =
      (DerivedCategory.homologyFunctorFactors C₂ n).hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        (F.mapHomologicalComplexHomologyIso (ComplexShape.up ℤ) n).hom.app K ≫
          F.map ((DerivedCategory.homologyFunctorFactors C₁ n).inv.app K) := by
  have hQ : (F.mapDerivedCategoryHomologyIso n).hom.app (DerivedCategory.Q.obj K) =
      (DerivedCategory.homologyFunctor C₂ n).map (F.mapDerivedCategoryFactors.hom.app K) ≫
        (DerivedCategory.homologyFunctorFactors C₂ n).hom.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
          (F.mapHomologicalComplexHomologyIso (ComplexShape.up ℤ) n).hom.app K ≫
            F.map ((DerivedCategory.homologyFunctorFactors C₁ n).inv.app K) := by
    simp only [Functor.mapDerivedCategoryHomologyIso, Functor.mapDerivedCategoryHomologyIsoAux,
      Localization.liftNatIso_hom, Localization.liftNatTrans_app,
      Localization.Lifting.compLeft_iso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.associator_hom_app,
      Iso.refl_inv, NatTrans.id_app, Category.id_comp, Category.comp_id,
      Localization.Lifting.compRight_iso]
    rfl
  rw [hQ, ← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]

end QLevel

section Chase

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]

/-- Let `L` be an exact functor and `F` a functor on derived categories whose comparison with `L` is
an isomorphism at `P`, and let `χ : F(P) ⟶ L(P)` correspond to that comparison.  Then the inverse of
the comparison followed by `χ` induces on cohomology the isomorphism for complexes. -/
private lemma homologyMap_inv_comparison_comp
    (L : A ⥤ B) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (n : ℤ) (F : DerivedCategory A ⥤ DerivedCategory B)
    (cmp : DerivedCategory.Q ⋙ F ⟶
      L.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (P : CochainComplex A ℤ) [IsIso (cmp.app P)]
    (χ : F.obj (DerivedCategory.Q.obj P) ⟶
      L.mapDerivedCategory.obj (DerivedCategory.Q.obj P))
    (h2 : χ ≫ L.mapDerivedCategoryFactors.hom.app P = cmp.app P) :
    (DerivedCategory.homologyFunctor B n).map (inv (cmp.app P)) ≫
        (DerivedCategory.homologyFunctor B n).map χ ≫
          (L.mapDerivedCategoryHomologyIso n).hom.app (DerivedCategory.Q.obj P) =
      (DerivedCategory.homologyFunctorFactors B n).hom.app
          ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
        (L.mapHomologicalComplexHomologyIso (ComplexShape.up ℤ) n).hom.app P ≫
          L.map ((DerivedCategory.homologyFunctorFactors A n).inv.app P) := by
  have hχ : inv (cmp.app P) ≫ χ = L.mapDerivedCategoryFactors.inv.app P := by
    rw [← cancel_epi (cmp.app P), ← Category.assoc, IsIso.hom_inv_id, Category.id_comp,
      ← h2, Category.assoc, Iso.hom_inv_id_app]
    exact (Category.comp_id χ).symm
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hχ]
  exact mapDerivedCategoryHomologyIso_factors_inv_comp L n P

/-- Let `L ⊣ R'` be an adjunction of exact functors, `F` a left derived functor of `L` whose
comparison is an isomorphism at `P`, `θ` the unit of the derived adjunction at `P` and `χ` the
isomorphism of `F` with `L` on derived categories. Then the cohomology of `θ` is the unit of `L ⊣
R'` at the cohomology of `P`. -/
private lemma homology_derivedUnit_app_Q
    (L : A ⥤ B) (R' : B ⥤ A) [L.Additive] [R'.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [PreservesFiniteLimits R'] [PreservesFiniteColimits R']
    (adj : L ⊣ R') (n : ℤ) (F : DerivedCategory A ⥤ DerivedCategory B)
    (cmp : DerivedCategory.Q ⋙ F ⟶
      L.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (P : CochainComplex A ℤ) (hcmp : IsIso (cmp.app P))
    (θ : DerivedCategory.Q.obj P ⟶
      R'.mapDerivedCategory.obj (F.obj (DerivedCategory.Q.obj P)))
    (χ : F.obj (DerivedCategory.Q.obj P) ⟶
      L.mapDerivedCategory.obj (DerivedCategory.Q.obj P))
    (h1 : θ = DerivedCategory.Q.map
          ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app P) ≫
        R'.mapDerivedCategoryFactors.inv.app
            ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
          R'.mapDerivedCategory.map (inv (cmp.app P)))
    (h2 : χ ≫ L.mapDerivedCategoryFactors.hom.app P = cmp.app P) :
    (DerivedCategory.homologyFunctor A n).map θ ≫
        (R'.mapDerivedCategoryHomologyIso n).hom.app (F.obj (DerivedCategory.Q.obj P)) ≫
          R'.map ((DerivedCategory.homologyFunctor B n).map χ ≫
            (L.mapDerivedCategoryHomologyIso n).hom.app (DerivedCategory.Q.obj P)) =
      adj.unit.app ((DerivedCategory.homologyFunctor A n).obj (DerivedCategory.Q.obj P)) := by
  have := hcmp
  have hB := homologyMap_inv_comparison_comp L n F cmp P χ h2
  have hA := mapDerivedCategoryHomologyIso_factors_inv_comp R' n
    ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
  have hu : (adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app P =
      (NatTrans.mapHomologicalComplex adj.unit (ComplexShape.up ℤ)).app P := rfl
  have nρ := (R'.mapDerivedCategoryHomologyIso n).hom.naturality (inv (cmp.app P))
  dsimp only [Functor.comp_map] at nρ
  have nh : (DerivedCategory.homologyFunctor A n).map
          (DerivedCategory.Q.map
            ((NatTrans.mapHomologicalComplex adj.unit (ComplexShape.up ℤ)).app P)) ≫
        (DerivedCategory.homologyFunctorFactors A n).hom.app
          ((R'.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) =
      (DerivedCategory.homologyFunctorFactors A n).hom.app P ≫
        (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n).map
          ((NatTrans.mapHomologicalComplex adj.unit (ComplexShape.up ℤ)).app P) :=
    (DerivedCategory.homologyFunctorFactors A n).hom.naturality
      ((NatTrans.mapHomologicalComplex adj.unit (ComplexShape.up ℤ)).app P)
  have nu := adj.unit.naturality ((DerivedCategory.homologyFunctorFactors A n).inv.app P)
  dsimp only [Functor.id_map, Functor.comp_map] at nu
  rw [h1, hu, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    Category.assoc, Category.assoc, reassoc_of% nρ, reassoc_of% hA,
    ← CategoryTheory.Functor.map_comp, hB, ← CategoryTheory.Functor.map_comp,
    Iso.inv_hom_id_app_assoc, CategoryTheory.Functor.map_comp, reassoc_of% nh,
    reassoc_of% (mapHomologicalComplexHomologyIso_unit_comp L R' adj
      (ComplexShape.up ℤ) n P), ← nu, Iso.hom_inv_id_app_assoc]
  rfl

end Chase

section Flat

variable {R T : Type u} [CommRing R] [CommRing T]
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w} (ModuleCat.{u} T)]

/-- For `f` flat, derived extension of scalars commutes with cohomology: `Hⁿ(K ⊗ᴸ_R T) ≅ T ⊗_R
Hⁿ(K)`. -/
def flatDerivedHomologyIso (f : R →+* T) (hf : f.Flat) (n : ℤ) :
    (totalDerivedExtensionScalars.{u, u, u} f).functor ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{u} T) n ≅
      DerivedCategory.homologyFunctor (ModuleCat.{u} R) n ⋙
        ModuleCat.extendScalars.{u, u, u} f :=
  letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  Functor.isoWhiskerRight (flatDerivedExtensionScalarsIso.{u, w} f hf) _ ≪≫
    (ModuleCat.extendScalars.{u, u, u} f).mapDerivedCategoryHomologyIso n

/-- For `f` flat, `flatDerivedExtensionScalarsIso` at a complex `P` corresponds to the comparison of
the derived extension of scalars at `P`. -/
private lemma flatDerivedExtensionScalarsIso_hom_app_comp_factors (f : R →+* T) (hf : f.Flat)
    (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
    (flatDerivedExtensionScalarsIso.{u, w} f hf).hom.app (DerivedCategory.Q.obj P) ≫
        (ModuleCat.extendScalars.{u, u, u} f).mapDerivedCategoryFactors.hom.app P =
      (totalDerivedExtensionScalars.{u, u, u} f).comparison.app P := by
  let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have hid : (mapHomologicalComplexIsoOfExtendScalars f
        (ModuleCat.extendScalars.{u, u, u} f) (Iso.refl _)).hom.app P = CategoryStruct.id _ :=
    CategoryTheory.Functor.map_id _ _
  exact (totalDerivedExtensionScalarsIsoMapDerivedCategory_app_comp_factors f
    (ModuleCat.extendScalars.{u, u, u} f) (Iso.refl _) P).trans
    ((congrArg (fun z ↦ (totalDerivedExtensionScalars.{u, u, u} f).comparison.app P ≫ z)
      hid).trans (Category.comp_id _))

/-- For `f` flat, the cohomology of the unit `N ⟶ N ⊗ᴸ_R T`, followed by `flatDerivedHomologyIso`,
is the unit `z ↦ 1 ⊗ z` at `Hⁿ(N)`. -/
theorem homology_derivedUnit_comp_flatDerivedHomologyIso_hom (f : R →+* T) (hf : f.Flat)
    (n : ℤ) (N : DerivedCategory (ModuleCat.{u} R)) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
          ((@derivedExtensionScalarsAdjunction.{u, u, u, w, w} R T _ _ f _ _
            (totalDerivedExtensionScalars.{u, u, u} f).functor
            (totalDerivedExtensionScalars.{u, u, u} f).comparison
            (totalDerivedExtensionScalars.{u, u, u} f).isLeftDerived).unit.app N) ≫
        ((ModuleCat.restrictScalars.{u} f).mapDerivedCategoryHomologyIso n).hom.app
            ((totalDerivedExtensionScalars.{u, u, u} f).functor.obj N) ≫
          (ModuleCat.restrictScalars.{u} f).map
            ((flatDerivedHomologyIso.{u, w} f hf n).hom.app N) =
      (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).unit.app
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj N) := by
  let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have key : Functor.whiskerRight
          (@derivedExtensionScalarsAdjunction.{u, u, u, w, w} R T _ _ f _ _
            (totalDerivedExtensionScalars.{u, u, u} f).functor
            (totalDerivedExtensionScalars.{u, u, u} f).comparison
            (totalDerivedExtensionScalars.{u, u, u} f).isLeftDerived).unit
          (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n) ≫
        Functor.whiskerLeft (totalDerivedExtensionScalars.{u, u, u} f).functor
          ((ModuleCat.restrictScalars.{u} f).mapDerivedCategoryHomologyIso n).hom ≫
        Functor.whiskerRight (flatDerivedHomologyIso.{u, w} f hf n).hom
          (ModuleCat.restrictScalars.{u} f) =
      Functor.whiskerLeft (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n)
        (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).unit := by
    refine Localization.natTrans_ext DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) (fun P ↦ ?_)
    have hfac := flatDerivedExtensionScalarsIso_hom_app_comp_factors.{u, w} f hf P
    have hcmp : IsIso ((totalDerivedExtensionScalars.{u, u, u} f).comparison.app P) :=
      hfac ▸ (inferInstance : IsIso
        ((flatDerivedExtensionScalarsIso.{u, w} f hf).hom.app (DerivedCategory.Q.obj P) ≫
          (ModuleCat.extendScalars.{u, u, u} f).mapDerivedCategoryFactors.hom.app P))
    have h1 := @derivedExtensionScalarsAdjunction_unit_app_eq.{u, u, u, w, w} R T _ _ f _ _
      (totalDerivedExtensionScalars.{u, u, u} f).functor
      (totalDerivedExtensionScalars.{u, u, u} f).comparison
      (totalDerivedExtensionScalars.{u, u, u} f).isLeftDerived P hcmp
    exact homology_derivedUnit_app_Q (ModuleCat.extendScalars.{u, u, u} f)
      (ModuleCat.restrictScalars.{u} f) (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f) n
      (totalDerivedExtensionScalars.{u, u, u} f).functor
      (totalDerivedExtensionScalars.{u, u, u} f).comparison P hcmp _ _ h1 hfac
  exact NatTrans.congr_app key N

/-- For `f` flat, the inverse of `flatDerivedHomologyIso` carries `1 ⊗ z` to the image of `z` under
the cohomology of the unit `N ⟶ N ⊗ᴸ_R T`. -/
theorem flatDerivedHomologyIso_inv_app_one_tmul (f : R →+* T) (hf : f.Flat) (n : ℤ)
    (N : DerivedCategory (ModuleCat.{u} R))
    (z : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj N) :
    ((flatDerivedHomologyIso.{u, w} f hf n).app N).inv.hom ((1 : T) ⊗ₜ[R, f] z) =
      (((ModuleCat.restrictScalars.{u} f).mapDerivedCategoryHomologyIso n).hom.app
            ((totalDerivedExtensionScalars.{u, u, u} f).functor.obj N)).hom
        (((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
          ((@derivedExtensionScalarsAdjunction.{u, u, u, w, w} R T _ _ f _ _
            (totalDerivedExtensionScalars.{u, u, u} f).functor
            (totalDerivedExtensionScalars.{u, u, u} f).comparison
            (totalDerivedExtensionScalars.{u, u, u} f).isLeftDerived).unit.app N)).hom z) := by
  have hw := congrArg (fun φ ↦ ModuleCat.Hom.hom φ z)
    (homology_derivedUnit_comp_flatDerivedHomologyIso_hom.{u, w} f hf n N)
  exact (congrArg (fun x ↦ ((flatDerivedHomologyIso.{u, w} f hf n).app N).inv.hom x)
    hw.symm).trans (ModuleCat.inv_hom_apply _ _)

end Flat

end RingTheory.TorIndependence
