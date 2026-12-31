/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/DegreeZeroCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.RightDerivedCoEdge
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion

/-!
# Cohomology of derived global sections on an affine scheme

Let `R` be a commutative ring and `E` a complex on `Spec R` with quasi-coherent cohomology.  Then
`Hⁿ(RΓ(Spec R, E)) ≅ Γ(Spec R, Hⁿ(E))`, naturally in `E`.  For a complex `K` of `𝒪`-modules that
represents `E`, the composite

`Hⁿ(Γ(Spec R, K)) ⟶ Hⁿ(RΓ(Spec R, K)) ≅ Γ(Spec R, Hⁿ(K))`

is the canonical comparison map of the left exact functor `Γ(Spec R, -)`.  This is [Stacks, Tag
06Z0], where `n = 0`.

## Main definitions

* `AlgebraicGeometry.derivedGlobalSectionsQuasicoherentCompHomologyIso`: the isomorphism.
* `AlgebraicGeometry.globalSectionsHomologyComparison`: the composite.

## Main results

* `AlgebraicGeometry.globalSectionsHomologyComparison_eq`: the composite is the canonical
  comparison map.

## References

* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty AlgebraicGeometry
open DCAG.Cohomology.RightDerivedCoEdge

universe w₁ w₂ u

namespace AlgebraicGeometry

variable (R : CommRingCat.{u}) [HasDerivedCategory.{w₁} (Spec R).Modules]
  [HasDerivedCategory.{w₂} (ModuleCat.{u} R)]

/-! ### The adjunction of associated sheaf and global sections -/

/-- The unit `P ⟶ Γ(Spec R, P̃)` of the adjunction. -/
def tildeGlobalSectionsUnit (P : ModuleCat.{u} R) :
    P ⟶ (globalSectionsOver (𝟙 (Spec R))).obj ((tilde.functor R).obj P) :=
  (tilde.adjunction (R := R)).unit.app P

omit [HasDerivedCategory.{w₁} (Spec R).Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} R)] in
/-- The unit `P ⟶ Γ(Spec R, P̃)` is natural. -/
@[reassoc]
lemma tildeGlobalSectionsUnit_naturality {P P' : ModuleCat.{u} R} (f : P ⟶ P') :
    tildeGlobalSectionsUnit R P ≫
        (globalSectionsOver (𝟙 (Spec R))).map ((tilde.functor R).map f) =
      f ≫ tildeGlobalSectionsUnit R P' :=
  ((tilde.adjunction (R := R)).unit.naturality f).symm

/-- `Γ(Spec R, P̃) ≅ P`, naturally in the `R`-module `P`. -/
def tildeCompGlobalSectionsOverIso :
    tilde.functor R ⋙ globalSectionsOver (𝟙 (Spec R)) ≅ 𝟭 (ModuleCat.{u} R) :=
  (asIso (tilde.adjunction (R := R)).unit).symm

omit [HasDerivedCategory.{w₁} (Spec R).Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} R)] in
/-- The inverse of `Γ(Spec R, P̃) ≅ P` is the unit. -/
@[simp]
lemma tildeCompGlobalSectionsOverIso_inv_app (P : ModuleCat.{u} R) :
    (tildeCompGlobalSectionsOverIso R).inv.app P = tildeGlobalSectionsUnit R P := rfl

/-- The map on global sections induced by the counit `Γ(Spec R, G)~ ⟶ G` is an isomorphism, for
every `𝒪`-module `G`. -/
instance isIso_map_counit (G : (Spec R).Modules) :
    IsIso ((globalSectionsOver (𝟙 (Spec R))).map ((tilde.adjunction (R := R)).counit.app G)) := by
  have h2 := (tilde.adjunction (R := R)).right_triangle_components G
  have h3 : IsIso ((moduleSpecΓFunctor (R := R)).map
      ((tilde.adjunction (R := R)).counit.app G)) := by
    have h4 : IsIso ((tilde.adjunction (R := R)).unit.app
        ((moduleSpecΓFunctor (R := R)).obj G) ≫
        (moduleSpecΓFunctor (R := R)).map ((tilde.adjunction (R := R)).counit.app G)) := by
      rw [h2]; infer_instance
    exact IsIso.of_isIso_comp_left
      ((tilde.adjunction (R := R)).unit.app ((moduleSpecΓFunctor (R := R)).obj G)) _
  exact h3

/-- The counit `Γ(Spec R, K)~ ⟶ K` for a complex `K` of `𝒪`-modules. -/
def tildeComplexCounit (K : CochainComplex (Spec R).Modules ℤ) :
    ((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((moduleSpecΓFunctor (R := R)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶
      K where
  f i := (tilde.adjunction (R := R)).counit.app (K.X i)
  comm' i j _ := ((tilde.adjunction (R := R)).counit.naturality (K.d i j)).symm

/-- The map on global sections induced by the counit `Γ(Spec R, K)~ ⟶ K` of a complex is an
isomorphism. -/
instance isIso_map_tildeComplexCounit (K : CochainComplex (Spec R).Modules ℤ) :
    IsIso (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (tildeComplexCounit R K)) := by
  have h : ∀ i : ℤ, IsIso ((((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (tildeComplexCounit R K)).f i) := fun i ↦
    inferInstanceAs (IsIso ((globalSectionsOver (𝟙 (Spec R))).map
      ((tilde.adjunction (R := R)).counit.app (K.X i))))
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The unit `N ⟶ Γ(Spec R, Ñ)` for a complex `N` of `R`-modules. -/
def tildeGlobalSectionsComplexUnitApp (N : CochainComplex (ModuleCat.{u} R) ℤ) :
    N ⟶ ((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj N) :=
  (tildeGlobalSectionsComplexUnit R).app N

omit [HasDerivedCategory.{w₁} (Spec R).Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} R)] in
/-- The unit of a complex `N` is in degree `i` that of `N_i`. -/
lemma tildeGlobalSectionsComplexUnitApp_f (N : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ) :
    (tildeGlobalSectionsComplexUnitApp R N).f i = tildeGlobalSectionsUnit R (N.X i) := by
  simp only [tildeGlobalSectionsComplexUnitApp, tildeGlobalSectionsComplexUnit, NatTrans.comp_app,
    HomologicalComplex.comp_f, moduleSpecΓIsoGlobalSectionsOver,
    Functor.mapHomologicalComplexIdIso, Functor.mapHomologicalComplexCompIso,
    NatTrans.mapHomologicalComplex, Functor.mapHomologicalComplex_obj_X, Functor.id_obj,
    NatIso.ofComponents_inv_app, HomologicalComplex.Hom.isoOfComponents_inv_f, Iso.refl_inv,
    Functor.comp_obj, Iso.refl_hom, NatIso.mapHomologicalComplex_inv_app_f, NatTrans.id_app,
    Category.comp_id, Category.id_comp]
  exact Category.comp_id _

/-- The unit of a complex of `R`-modules is an isomorphism. -/
instance isIso_tildeGlobalSectionsComplexUnitApp (N : CochainComplex (ModuleCat.{u} R) ℤ) :
    IsIso (tildeGlobalSectionsComplexUnitApp R N) :=
  inferInstanceAs (IsIso ((tildeGlobalSectionsComplexUnit R).app N))

omit [HasDerivedCategory.{w₁} (Spec R).Modules] in
/-- The image in `D(R)` of the unit of a complex is that of the natural transformation. -/
lemma Q_map_tildeGlobalSectionsComplexUnitApp (N : CochainComplex (ModuleCat.{u} R) ℤ) :
    DerivedCategory.Q.map (tildeGlobalSectionsComplexUnitApp R N) =
      DerivedCategory.Q.map ((tildeGlobalSectionsComplexUnit R).app N) := rfl

/-! ### Complexes of modules -/

/-- `Hⁿ(Ñ) ≅ Hⁿ(N)~` for a complex `N` of `R`-modules. -/
def tildeHomologyIso (N : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj N).homology n ≅
      (tilde.functor R).obj (N.homology n) :=
  asIso (homologyToMapHomology (tilde.functor R) N n)

omit [HasDerivedCategory.{w₁} (Spec R).Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} R)] in
/-- The unit at the cycles of `N` is compatible with the comparison maps on cycles of the two
functors. -/
lemma tildeGlobalSectionsUnit_cycles (N : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    tildeGlobalSectionsUnit R (N.cycles n) ≫
        (globalSectionsOver (𝟙 (Spec R))).map (mapCycles (tilde.functor R) N n) ≫
          mapCycles (globalSectionsOver (𝟙 (Spec R)))
            (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj N) n =
      HomologicalComplex.cyclesMap (tildeGlobalSectionsComplexUnitApp R N) n := by
  rw [← cancel_mono ((((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (((tilde.functor R).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj N)).iCycles n), Category.assoc, Category.assoc,
    mapCycles_i, ← Functor.map_comp, mapCycles_i, HomologicalComplex.cyclesMap_i,
    tildeGlobalSectionsComplexUnitApp_f]
  exact tildeGlobalSectionsUnit_naturality R (N.iCycles n)

omit [HasDerivedCategory.{w₁} (Spec R).Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} R)] in
/-- The unit at the cycles of `N` is the map induced by the unit of `N` followed by the inverses of
the comparison maps on cycles. -/
lemma tildeGlobalSectionsUnit_cycles_eq (N : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    tildeGlobalSectionsUnit R (N.cycles n) =
      HomologicalComplex.cyclesMap (tildeGlobalSectionsComplexUnitApp R N) n ≫
        (mapCyclesIso (globalSectionsOver (𝟙 (Spec R)))
          (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj N) n).inv ≫
        (globalSectionsOver (𝟙 (Spec R))).map (mapCyclesIso (tilde.functor R) N n).inv := by
  rw [← tildeGlobalSectionsUnit_cycles R N n]
  simp only [mapCyclesIso, asIso_inv, Category.assoc, IsIso.hom_inv_id_assoc]
  rw [← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.comp_id]

omit [HasDerivedCategory.{w₁} (Spec R).Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} R)] in
/-- The composite `Hⁿ(N) ⟶ Hⁿ(Γ(Spec R, Ñ)) ⟶ Γ(Spec R, Hⁿ(Ñ)) ≅ Γ(Spec R, Hⁿ(N)~)` is the unit at
`Hⁿ(N)`. -/
lemma tildeGlobalSectionsUnit_homology_eq (N : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    HomologicalComplex.homologyMap (tildeGlobalSectionsComplexUnitApp R N) n ≫
        homologyToMapHomology (globalSectionsOver (𝟙 (Spec R)))
          (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj N) n ≫
        (globalSectionsOver (𝟙 (Spec R))).map (tildeHomologyIso R N n).hom =
      tildeGlobalSectionsUnit R (N.homology n) := by
  refine (cancel_epi (N.homologyπ n)).mp ?_
  rw [HomologicalComplex.homologyπ_naturality_assoc,
    homologyπ_comp_homologyToMapHomology_assoc, ← Functor.map_comp,
    show (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj N).homologyπ n ≫
        (tildeHomologyIso R N n).hom =
      (mapCyclesIso (tilde.functor R) N n).inv ≫ (tilde.functor R).map (N.homologyπ n) from
      homologyπ_comp_homologyToMapHomology (tilde.functor R) N n,
    Functor.map_comp, ← tildeGlobalSectionsUnit_naturality R (N.homologyπ n),
    tildeGlobalSectionsUnit_cycles_eq R N n]
  simp only [Category.assoc]

/-- `Γ(Spec R, Hⁿ(Ñ)) ≅ Hⁿ(N)`, naturally in the complex `N` of `R`-modules. -/
def tildeHomologyGlobalSectionsIso (n : ℤ) :
    (tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomologicalComplex.homologyFunctor (Spec R).Modules (ComplexShape.up ℤ) n ⋙
          globalSectionsOver (𝟙 (Spec R)) ≅
      HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) n :=
  NatIso.ofComponents
    (fun N ↦ (globalSectionsOver (𝟙 (Spec R))).mapIso (tildeHomologyIso R N n) ≪≫
      (tildeCompGlobalSectionsOverIso R).app (N.homology n))
    (fun {N₁ N₂} φ ↦ by
      have h1 := homologyToMapHomology_naturality (tilde.functor R) φ n
      have h2 := (tildeCompGlobalSectionsOverIso R).hom.naturality
        (HomologicalComplex.homologyMap φ n)
      dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at h2
      change (globalSectionsOver (𝟙 (Spec R))).map
            (HomologicalComplex.homologyMap (((tilde.functor R).mapHomologicalComplex
              (ComplexShape.up ℤ)).map φ) n) ≫
            ((globalSectionsOver (𝟙 (Spec R))).map
                (homologyToMapHomology (tilde.functor R) N₂ n) ≫
              (tildeCompGlobalSectionsOverIso R).hom.app (N₂.homology n)) =
          ((globalSectionsOver (𝟙 (Spec R))).map
                (homologyToMapHomology (tilde.functor R) N₁ n) ≫
              (tildeCompGlobalSectionsOverIso R).hom.app (N₁.homology n)) ≫
            HomologicalComplex.homologyMap φ n
      rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, h1,
        CategoryTheory.Functor.map_comp, Category.assoc, h2, ← Category.assoc])

omit [HasDerivedCategory.{w₁} (Spec R).Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} R)] in
/-- The inverse of `Γ(Spec R, Hⁿ(Ñ)) ≅ Hⁿ(N)` is the unit at `Hⁿ(N)` followed by `Hⁿ(N)~ ≅ Hⁿ(Ñ)`.
-/
lemma tildeHomologyGlobalSectionsIso_inv_app (n : ℤ) (N : CochainComplex (ModuleCat.{u} R) ℤ) :
    (tildeHomologyGlobalSectionsIso R n).inv.app N =
      tildeGlobalSectionsUnit R (N.homology n) ≫
        (globalSectionsOver (𝟙 (Spec R))).map (tildeHomologyIso R N n).inv := by
  rfl

/-! ### The computation at an object of `D(R)` -/

/-- `Γ(Spec R, Hⁿ(M̃)) ≅ Hⁿ(M)`, for the objects `M` of `D(R)` given by complexes. -/
def derivedTildeCompHomologyGlobalSectionsIsoAux (n : ℤ) :
    DerivedCategory.Q ⋙ (derivedTilde R ⋙
        ((DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
            (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).ι ⋙
          DerivedCategory.homologyFunctor (Spec R).Modules n ⋙
            globalSectionsOver (𝟙 (Spec R)))) ≅
      DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} R) n :=
  Functor.isoWhiskerLeft DerivedCategory.Q (Functor.associator _ _ _).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedTildeFactors R)
      (DerivedCategory.homologyFunctor (Spec R).Modules n ⋙ globalSectionsOver (𝟙 (Spec R))) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft ((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ))
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors (Spec R).Modules n)
          (globalSectionsOver (𝟙 (Spec R)))) ≪≫
    tildeHomologyGlobalSectionsIso R n ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n).symm

/-- The isomorphism `Γ(Spec R, Hⁿ(Ñ)) ≅ Hⁿ(N)` in the derived category is that of the complexes. -/
lemma derivedTildeCompHomologyGlobalSectionsIsoAux_hom_app (n : ℤ)
    (N : CochainComplex (ModuleCat.{u} R) ℤ) :
    (derivedTildeCompHomologyGlobalSectionsIsoAux R n).hom.app N =
      (globalSectionsOver (𝟙 (Spec R))).map
          ((DerivedCategory.homologyFunctor (Spec R).Modules n).map
            ((derivedTildeFactors R).hom.app N)) ≫
        (globalSectionsOver (𝟙 (Spec R))).map
          ((DerivedCategory.homologyFunctorFactors (Spec R).Modules n).hom.app
            (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj N)) ≫
        (tildeHomologyGlobalSectionsIso R n).hom.app N ≫
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n).inv.app N := by
  simp [derivedTildeCompHomologyGlobalSectionsIsoAux]

/-- `Γ(Spec R, Hⁿ(M̃)) ≅ Hⁿ(M)`, naturally in the object `M` of `D(R)`. -/
def derivedTildeCompHomologyGlobalSectionsIso (n : ℤ) :
    derivedTilde R ⋙ ((DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
        (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).ι ⋙
      DerivedCategory.homologyFunctor (Spec R).Modules n ⋙
        globalSectionsOver (𝟙 (Spec R))) ≅
      DerivedCategory.homologyFunctor (ModuleCat.{u} R) n :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ (derivedTilde R ⋙
      ((DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
          (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).ι ⋙
        DerivedCategory.homologyFunctor (Spec R).Modules n ⋙
          globalSectionsOver (𝟙 (Spec R)))))
    (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} R) n) _ _
    (h₁ := Localization.Lifting.compLeft _ _ _) (h₂ := Localization.Lifting.compLeft _ _ _)
    (derivedTildeCompHomologyGlobalSectionsIsoAux R n)

/-- At a complex `N` the isomorphism `Γ(Spec R, Hⁿ(M̃)) ≅ Hⁿ(M)` is that constructed for complexes.
-/
lemma derivedTildeCompHomologyGlobalSectionsIso_hom_app_Q (n : ℤ)
    (N : CochainComplex (ModuleCat.{u} R) ℤ) :
    (derivedTildeCompHomologyGlobalSectionsIso R n).hom.app (DerivedCategory.Q.obj N) =
      (derivedTildeCompHomologyGlobalSectionsIsoAux R n).hom.app N := by
  simp [derivedTildeCompHomologyGlobalSectionsIso]

/-- `Hⁿ(RΓ(Spec R, E)) ≅ Γ(Spec R, Hⁿ(E))`, naturally in the complex `E` with quasi-coherent
cohomology.  See [Stacks, Tag 06Z0]. -/
def derivedGlobalSectionsQuasicoherentCompHomologyIso (n : ℤ) :
    derivedGlobalSectionsQuasicoherent R ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{u} R) n ≅
      (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
        (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).ι ⋙
        DerivedCategory.homologyFunctor (Spec R).Modules n ⋙
          globalSectionsOver (𝟙 (Spec R)) :=
  Functor.isoWhiskerLeft (derivedGlobalSectionsQuasicoherent R)
      (derivedTildeCompHomologyGlobalSectionsIso R n).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (asIso (derivedTildeQuasicoherentAdjunction R).counit) _ ≪≫
    Functor.leftUnitor _

/-- The isomorphism `Hⁿ(RΓ(Spec R, E)) ≅ Γ(Spec R, Hⁿ(E))` in terms of `Γ(Spec R, Hⁿ(M̃)) ≅ Hⁿ(M)`
for `M = RΓ(Spec R, E)` and the counit `M̃ ⟶ E`. -/
lemma derivedGlobalSectionsQuasicoherentCompHomologyIso_hom_app (n : ℤ)
    (E : (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).FullSubcategory) :
    (derivedGlobalSectionsQuasicoherentCompHomologyIso R n).hom.app E =
      (derivedTildeCompHomologyGlobalSectionsIso R n).inv.app
          ((derivedGlobalSectionsQuasicoherent R).obj E) ≫
        ((DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
          (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).ι ⋙
            DerivedCategory.homologyFunctor (Spec R).Modules n ⋙
              globalSectionsOver (𝟙 (Spec R))).map
          ((derivedTildeQuasicoherentAdjunction R).counit.app E) := by
  simp [derivedGlobalSectionsQuasicoherentCompHomologyIso]

/-- The units of the adjunctions of `D(R)` with `D(𝒪)` and with its subcategory of complexes with
quasi-coherent cohomology are equal. -/
lemma derivedTildeQuasicoherentAdjunction_unit_app (M : DerivedCategory (ModuleCat.{u} R)) :
    (derivedTildeQuasicoherentAdjunction R).unit.app M =
      (derivedTildeGlobalSectionsAdjunction R).val.unit.app M := by
  have key : (Adjunction.restrictFullyFaithful (derivedTildeGlobalSectionsAdjunction R).val
        (Functor.FullyFaithful.id _)
        ((DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
          (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).fullyFaithfulι)
        (Functor.leftUnitor _) (Functor.rightUnitor _).symm).unit.app M =
      (derivedTildeGlobalSectionsAdjunction R).val.unit.app M := by
    have h := Adjunction.map_restrictFullyFaithful_unit_app
      (derivedTildeGlobalSectionsAdjunction R).val (Functor.FullyFaithful.id _)
      ((DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
        (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).fullyFaithfulι)
      (Functor.leftUnitor _) (Functor.rightUnitor _).symm M
    simp only [Functor.id_map, Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app,
      Iso.symm_hom] at h
    simpa using h
  exact key

/-- At `E = M̃`, the composite `Hⁿ(M) ⟶ Hⁿ(RΓ(Spec R, M̃)) ≅ Γ(Spec R, Hⁿ(M̃))` is the inverse of
`Γ(Spec R, Hⁿ(M̃)) ≅ Hⁿ(M)`. -/
lemma homologyFunctor_map_unit_comp_derivedGlobalSectionsQuasicoherentCompHomologyIso (n : ℤ)
    (M : DerivedCategory (ModuleCat.{u} R)) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
          ((derivedTildeQuasicoherentAdjunction R).unit.app M) ≫
        (derivedGlobalSectionsQuasicoherentCompHomologyIso R n).hom.app
          ((derivedTilde R).obj M) =
      (derivedTildeCompHomologyGlobalSectionsIso R n).inv.app M := by
  have hnat := (derivedTildeCompHomologyGlobalSectionsIso R n).inv.naturality
    ((derivedTildeQuasicoherentAdjunction R).unit.app M)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  rw [derivedGlobalSectionsQuasicoherentCompHomologyIso_hom_app, ← Category.assoc, hnat,
    Category.assoc]
  dsimp only [Functor.comp_map, Functor.id_obj]
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, Adjunction.left_triangle_components]
  simp

/-- `Hⁿ(RΓ(Spec R, E)) ≅ Γ(Spec R, Hⁿ(E))` for one complex `E` with quasi-coherent cohomology. -/
def homologyDerivedGlobalSectionsQuasicoherentObjIso (n : ℤ)
    (E : (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).FullSubcategory) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj
        ((derivedGlobalSectionsQuasicoherent R).obj E) ≅
      (globalSectionsOver (𝟙 (Spec R))).obj
        ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj E.obj) :=
  (derivedGlobalSectionsQuasicoherentCompHomologyIso R n).app E

/-! ### The canonical comparison map -/

/-- The complex of sheaves of a complex of `R`-modules has quasi-coherent cohomology. -/
lemma derivedQuasicoherent_Q_obj_mapHomologicalComplex_tilde
    (N : CochainComplex (ModuleCat.{u} R) ℤ) :
    (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
        (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf))
      (DerivedCategory.Q.obj
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj N)) :=
  fun n ↦ (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
    ((DerivedCategory.homologyFunctor (Spec R).Modules n).mapIso ((derivedTildeFactors R).app N))
    (((derivedTilde R).obj (DerivedCategory.Q.obj N)).2 n)

/-- The composite `Hⁿ(Γ(Spec R, K)) ⟶ Hⁿ(RΓ(Spec R, K)) ≅ Γ(Spec R, Hⁿ(K))` for a complex `K` with
quasi-coherent cohomology. -/
def globalSectionsHomologyComparison (n : ℤ) (K : CochainComplex (Spec R).Modules ℤ)
    (hK : (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)) (DerivedCategory.Q.obj K)) :
    (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K).homology n ⟶
      (globalSectionsOver (𝟙 (Spec R))).obj (K.homology n) :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n).inv.app
      (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
      (globalSectionsComplexComparison (𝟙 (Spec R)) K) ≫
    (derivedGlobalSectionsQuasicoherentCompHomologyIso R n).hom.app
      ⟨DerivedCategory.Q.obj K, hK⟩ ≫
    (globalSectionsOver (𝟙 (Spec R))).map
      ((DerivedCategory.homologyFunctorFactors (Spec R).Modules n).hom.app K)

/-- The composite of four commutative squares is commutative. -/
private theorem comp_four_squares {C : Type*} [Category C] {x₀ x₁ x₂ x₃ x₄ y₀ y₁ y₂ y₃ y₄ : C}
    {v₀ : x₀ ⟶ y₀} {v₁ : x₁ ⟶ y₁} {v₂ : x₂ ⟶ y₂} {v₃ : x₃ ⟶ y₃} {v₄ : x₄ ⟶ y₄}
    {p₁ : x₀ ⟶ x₁} {p₂ : x₁ ⟶ x₂} {p₃ : x₂ ⟶ x₃} {p₄ : x₃ ⟶ x₄}
    {q₁ : y₀ ⟶ y₁} {q₂ : y₁ ⟶ y₂} {q₃ : y₂ ⟶ y₃} {q₄ : y₃ ⟶ y₄} (s₁ : v₀ ≫ q₁ = p₁ ≫ v₁)
    (s₂ : v₁ ≫ q₂ = p₂ ≫ v₂) (s₃ : v₂ ≫ q₃ = p₃ ≫ v₃) (s₄ : v₃ ≫ q₄ = p₄ ≫ v₄) :
    v₀ ≫ q₁ ≫ q₂ ≫ q₃ ≫ q₄ = (p₁ ≫ p₂ ≫ p₃ ≫ p₄) ≫ v₄ := by
  rw [reassoc_of% s₁, reassoc_of% s₂, reassoc_of% s₃, s₄]
  simp only [Category.assoc]

/-- The composite `Hⁿ(Γ(Spec R, K)) ⟶ Γ(Spec R, Hⁿ(K))` is natural in the complex `K`. -/
lemma globalSectionsHomologyComparison_naturality (n : ℤ)
    {K L : CochainComplex (Spec R).Modules ℤ}
    (hK : (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)) (DerivedCategory.Q.obj K))
    (hL : (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)) (DerivedCategory.Q.obj L))
    (φ : K ⟶ L) :
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) n).map
          (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex
            (ComplexShape.up ℤ)).map φ) ≫ globalSectionsHomologyComparison R n L hL =
      globalSectionsHomologyComparison R n K hK ≫
        (globalSectionsOver (𝟙 (Spec R))).map (HomologicalComplex.homologyMap φ n) := by
  let ψ : (⟨DerivedCategory.Q.obj K, hK⟩ :
      (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
        (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).FullSubcategory) ⟶
      ⟨DerivedCategory.Q.obj L, hL⟩ := ObjectProperty.homMk (DerivedCategory.Q.map φ)
  have a2 : DerivedCategory.Q.map (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex
          (ComplexShape.up ℤ)).map φ) ≫ globalSectionsComplexComparison (𝟙 (Spec R)) L =
      globalSectionsComplexComparison (𝟙 (Spec R)) K ≫
        (derivedGlobalSectionsOver (𝟙 (Spec R))).map (DerivedCategory.Q.map φ) := by
    have h := (globalSectionsComplexComparisonNatTrans (𝟙 (Spec R))).naturality φ
    rw [globalSectionsComplexComparisonNatTrans_app,
      globalSectionsComplexComparisonNatTrans_app] at h
    exact h
  exact comp_four_squares
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n).inv.naturality _)
    ((CommSq.mk a2).map (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n)).w
    ((derivedGlobalSectionsQuasicoherentCompHomologyIso R n).hom.naturality ψ)
    ((CommSq.mk ((DerivedCategory.homologyFunctorFactors (Spec R).Modules n).hom.naturality φ)).map
      (globalSectionsOver (𝟙 (Spec R)))).w

omit [HasDerivedCategory.{w₁} (Spec R).Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} R)] in
/-- The composite `Hⁿ(N) ⟶ Hⁿ(Γ(Spec R, Ñ)) ⟶ Γ(Spec R, Hⁿ(Ñ))` is the unit at `Hⁿ(N)` followed by
`Hⁿ(N)~ ≅ Hⁿ(Ñ)`. -/
private lemma homologyMap_unit_comp_homologyToMapHomology (n : ℤ)
    (N : CochainComplex (ModuleCat.{u} R) ℤ) :
    HomologicalComplex.homologyMap (tildeGlobalSectionsComplexUnitApp R N) n ≫
        homologyToMapHomology (globalSectionsOver (𝟙 (Spec R)))
          (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj N) n =
      tildeGlobalSectionsUnit R (N.homology n) ≫
        (globalSectionsOver (𝟙 (Spec R))).map (tildeHomologyIso R N n).inv := by
  rw [← tildeGlobalSectionsUnit_homology_eq R N n]
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- The composite `Hⁿ(N) ≅ Γ(Spec R, Hⁿ(Ñ))` in the derived category is `Hⁿ` of the unit of the
complex `N` followed by `Hⁿ(Γ(Spec R, Ñ)) ⟶ Hⁿ(RΓ(Spec R, Ñ)) ≅ Γ(Spec R, Hⁿ(Ñ))`. -/
private lemma derivedTildeCompHomologyGlobalSectionsIso_inv_app_Q_comp (n : ℤ)
    (N : CochainComplex (ModuleCat.{u} R) ℤ)
    (h : (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)) (DerivedCategory.Q.obj
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj N))) :
    (derivedTildeCompHomologyGlobalSectionsIso R n).inv.app
          (DerivedCategory.Q.obj N) ≫
        (globalSectionsOver (𝟙 (Spec R))).map
          ((DerivedCategory.homologyFunctor (Spec R).Modules n).map
            ((derivedTildeFactors R).hom.app N)) =
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
          (DerivedCategory.Q.map (tildeGlobalSectionsComplexUnitApp R N)) ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
          (globalSectionsComplexComparison (𝟙 (Spec R))
            (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj N)) ≫
        (derivedGlobalSectionsQuasicoherentCompHomologyIso R n).hom.app
          ⟨DerivedCategory.Q.obj
            (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj N), h⟩ := by
  let e : (derivedTilde R).obj (DerivedCategory.Q.obj N) ⟶
      (⟨DerivedCategory.Q.obj (((tilde.functor R).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj N), h⟩ :
        (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
          (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).FullSubcategory) :=
    ObjectProperty.homMk ((derivedTildeFactors R).hom.app N)
  have hιe : (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).ι.map e =
      (derivedTildeFactors R).hom.app N := rfl
  have hθ := (derivedGlobalSectionsQuasicoherentCompHomologyIso R n).hom.naturality e
  dsimp only [derivedGlobalSectionsQuasicoherent, Functor.comp_obj, Functor.comp_map] at hθ
  rw [hιe] at hθ
  have hun := homologyFunctor_map_unit_comp_derivedGlobalSectionsQuasicoherentCompHomologyIso
    R n (DerivedCategory.Q.obj N)
  rw [derivedTildeQuasicoherentAdjunction_unit_app] at hun
  have hAD := ((CommSq.mk ((derivedTildeGlobalSectionsAdjunction R).2 N)).map
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n)).w
  rw [← hun, Category.assoc]
  refine (congrArg (_ ≫ ·) hθ.symm).trans ?_
  exact (reassoc_of% hAD) _

/-- The composite `Hⁿ(N) ≅ Γ(Spec R, Hⁿ(Ñ))` in the derived category is that for complexes. -/
private lemma derivedTildeCompHomologyGlobalSectionsIso_inv_app_Q (n : ℤ)
    (N : CochainComplex (ModuleCat.{u} R) ℤ) :
    (derivedTildeCompHomologyGlobalSectionsIso R n).inv.app
        (DerivedCategory.Q.obj N) ≫
        ((globalSectionsOver (𝟙 (Spec R))).map
            ((DerivedCategory.homologyFunctor (Spec R).Modules n).map
              ((derivedTildeFactors R).hom.app N)) ≫
          (globalSectionsOver (𝟙 (Spec R))).map
            ((DerivedCategory.homologyFunctorFactors (Spec R).Modules n).hom.app
              (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj N))) =
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n).hom.app N ≫
        (tildeHomologyGlobalSectionsIso R n).inv.app N := by
  rw [← Iso.app_inv, Iso.inv_comp_eq, Iso.app_hom,
    derivedTildeCompHomologyGlobalSectionsIso_hom_app_Q,
    derivedTildeCompHomologyGlobalSectionsIsoAux_hom_app]
  simp

/-- If `u ≫ a = a' ≫ u'`, `p ≫ q = u' ≫ b ≫ c`, `p ≫ q ≫ d = f ≫ t` and `a' ≫ f = 𝟙`, then
`u ≫ a ≫ b ≫ c ≫ d = t`. -/
private theorem comp_eq_of_square {C : Type*} [Category C] {x x' y y' z w v s : C} {u : x ⟶ y}
    {a : y ⟶ y'} {a' : x ⟶ x'} {u' : x' ⟶ y'} {b : y' ⟶ z} {c : z ⟶ w} {d : w ⟶ v} {p : x' ⟶ s}
    {q : s ⟶ w} {f : x' ⟶ x} {t : x ⟶ v} (h₁ : u ≫ a = a' ≫ u') (h₂ : p ≫ q = u' ≫ b ≫ c)
    (h₃ : p ≫ q ≫ d = f ≫ t) (h₄ : a' ≫ f = 𝟙 x) : u ≫ a ≫ b ≫ c ≫ d = t := by
  rw [reassoc_of% h₁, ← reassoc_of% h₂, h₃, reassoc_of% h₄]

/-- For the complex of sheaves of a complex of `R`-modules, the composite `Hⁿ(Γ(Spec R, K)) ⟶
Γ(Spec R, Hⁿ(K))` is the canonical comparison map. -/
lemma globalSectionsHomologyComparison_tilde (n : ℤ) (N : CochainComplex (ModuleCat.{u} R) ℤ)
    (h : (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)) (DerivedCategory.Q.obj
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj N))) :
    globalSectionsHomologyComparison R n
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj N) h =
      homologyToMapHomology (globalSectionsOver (𝟙 (Spec R)))
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj N) n := by
  rw [← cancel_epi (HomologicalComplex.homologyMap (tildeGlobalSectionsComplexUnitApp R N) n),
    homologyMap_unit_comp_homologyToMapHomology, ← tildeHomologyGlobalSectionsIso_inv_app]
  exact comp_eq_of_square
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n).inv.naturality
      (tildeGlobalSectionsComplexUnitApp R N))
    (derivedTildeCompHomologyGlobalSectionsIso_inv_app_Q_comp R n N h)
    (derivedTildeCompHomologyGlobalSectionsIso_inv_app_Q R n N)
    (Iso.inv_hom_id_app (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n) N)

/-- **Stacks Project, Tag 06Z0**, in all degrees.  For every complex `K` of `𝒪`-modules on `Spec R`
with quasi-coherent cohomology, the composite `Hⁿ(Γ(Spec R, K)) ⟶ Hⁿ(RΓ(Spec R, K)) ≅ Γ(Spec R,
Hⁿ(K))` is the canonical comparison map of the left exact functor `Γ(Spec R, -)`. -/
lemma globalSectionsHomologyComparison_eq (n : ℤ) (K : CochainComplex (Spec R).Modules ℤ)
    (hK : (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)) (DerivedCategory.Q.obj K)) :
    globalSectionsHomologyComparison R n K hK =
      homologyToMapHomology (globalSectionsOver (𝟙 (Spec R))) K n := by
  have hqc := derivedQuasicoherent_Q_obj_mapHomologicalComplex_tilde R
    (((moduleSpecΓFunctor (R := R)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
  have hnat := globalSectionsHomologyComparison_naturality R n hqc hK (tildeComplexCounit R K)
  have hA := globalSectionsHomologyComparison_tilde R n
    (((moduleSpecΓFunctor (R := R)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) hqc
  have hcnat := homologyToMapHomology_naturality (globalSectionsOver (𝟙 (Spec R)))
    (tildeComplexCounit R K) n
  rw [← cancel_epi (HomologicalComplex.homologyMap
    (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (tildeComplexCounit R K)) n), hcnat, ← hA]
  exact hnat

end AlgebraicGeometry

end
