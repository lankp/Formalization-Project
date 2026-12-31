/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Locality/DegreeZeroSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.SectionsExact.Basic

/-!
# Degree-zero cohomology over an open subset is sections

`H⁰(U, F) ≅ Γ(U, F)` for a sheaf of modules `F`, naturally in `F` and in the open subset `U`.

## Main results

* `CategoryTheory.Functor.toRightDerivedZero_naturality`: the map from a functor to its zeroth right
  derived functor is natural in the functor.
* `HzeroIso`: the isomorphism `H⁰(U, -) ≅ Γ(U, -)`.
* `Hzero_map`, `Hzero_Hrestrict`: it is natural in the sheaf and in `U`.

## References

* [Stacks Project, Tag 01E3](https://stacks.math.columbia.edu/tag/01E3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Opposite TopologicalSpace

universe v u w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {D : Type*} [Category* D]
  [Abelian C] [HasInjectiveResolutions C] [Abelian D]

omit [HasInjectiveResolutions C] in
/-- For an injective resolution `P`, the map from `F Y` to the cycles of `F P` is natural in `F`. -/
private theorem InjectiveResolution.toRightDerivedZero'_comp_cyclesMap {F G : C ⥤ D} [F.Additive]
    [G.Additive] (α : F ⟶ G) {Y : C} (P : InjectiveResolution Y) :
    P.toRightDerivedZero' F ≫ HomologicalComplex.cyclesMap
        ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app P.cocomplex) 0 =
      α.app Y ≫ P.toRightDerivedZero' G := by
  rw [← cancel_mono (HomologicalComplex.iCycles
    ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj P.cocomplex) 0)]
  simp only [assoc, HomologicalComplex.cyclesMap_i, toRightDerivedZero'_comp_iCycles,
    toRightDerivedZero'_comp_iCycles_assoc, NatTrans.mapHomologicalComplex_app_f]
  simpa using α.naturality (P.ι.f 0)

/-- **The unit of the zeroth right derived functor is natural in the functor, componentwise.** -/
theorem Functor.toRightDerivedZero_naturality_app {F G : C ⥤ D} [F.Additive] [G.Additive]
    (α : F ⟶ G) (Y : C) :
    F.toRightDerivedZero.app Y ≫ (NatTrans.rightDerived α 0).app Y =
      α.app Y ≫ G.toRightDerivedZero.app Y := by
  let P : InjectiveResolution Y := injectiveResolution Y
  let φ := (NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app P.cocomplex
  rw [P.toRightDerivedZero_eq F, P.toRightDerivedZero_eq G,
    InjectiveResolution.rightDerived_app_eq α P 0, assoc]
  refine (whisker_eq _ ((assoc _ _ _).trans
    (whisker_eq _ (Iso.inv_hom_id_assoc _ _)))).trans ?_
  have hφ : (CochainComplex.isoHomologyπ₀ _).hom ≫ HomologicalComplex.homologyMap φ 0 =
      HomologicalComplex.cyclesMap φ 0 ≫ (CochainComplex.isoHomologyπ₀ _).hom :=
    HomologicalComplex.homologyπ_naturality φ 0
  refine (whisker_eq _ ((assoc _ _ _).symm.trans
    ((eq_whisker hφ _).trans (assoc _ _ _)))).trans ?_
  exact (assoc _ _ _).symm.trans ((eq_whisker (P.toRightDerivedZero'_comp_cyclesMap α) _).trans
    (assoc _ _ _))

/-- **The unit of the zeroth right derived functor is natural in the functor.** -/
theorem Functor.toRightDerivedZero_naturality {F G : C ⥤ D} [F.Additive] [G.Additive]
    (α : F ⟶ G) :
    F.toRightDerivedZero ≫ NatTrans.rightDerived α 0 = α ≫ G.toRightDerivedZero := by
  ext Y
  simpa using Functor.toRightDerivedZero_naturality_app α Y

end CategoryTheory

variable {X : Type u} [TopologicalSpace X]
  (R : Sheaf (Opens.grothendieckTopology X) RingCat)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{w}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [EnoughInjectives (SheafOfModules.{w} R)]

/-- **The comparison between degree-zero cohomology over `U` and sections over `U`.** -/
noncomputable def HzeroIso (U : Opens X) : Hfunctor R U 0 ≅ secF R U :=
  Functor.rightDerivedZeroIsoSelf (secF.{u, _, w} R U)

/-- The comparison map `H⁰(U, ℱ) ⟶ Γ(U, ℱ)` is bijective. -/
theorem bijective_Hzero (U : Opens X) (G : SheafOfModules.{w} R) :
    Function.Bijective (ConcreteCategory.hom ((HzeroIso R U).hom.app G)) :=
  ConcreteCategory.bijective_of_isIso ((HzeroIso R U).hom.app G)

/-- **The comparison map is natural in the sheaf**: it carries the map induced on degree-zero
cohomology by a morphism of sheaves to the map induced on sections. -/
theorem Hzero_map (U : Opens X) {G G' : SheafOfModules.{w} R} (φ : G ⟶ G')
    (ξ : (Hgroup R U 0 G : Type w)) :
    ConcreteCategory.hom ((HzeroIso R U).hom.app G')
        (ConcreteCategory.hom ((Hfunctor R U 0).map φ) ξ) =
      ConcreteCategory.hom ((secF R U).map φ)
        (ConcreteCategory.hom ((HzeroIso R U).hom.app G) ξ) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    (HzeroIso R U).hom.naturality φ]

/-- **The comparison is natural in the open**: it carries the restriction of cohomology classes
to the restriction of sections. -/
theorem HzeroIso_hom_HrestrictNT {U V : Opens X} (h : U ≤ V) :
    HrestrictNT R h 0 ≫ (HzeroIso R U).hom = (HzeroIso R V).hom ≫ secRestrict R h := by
  have hn : (HzeroIso R V).inv ≫ HrestrictNT R h 0 =
      secRestrict R h ≫ (HzeroIso R U).inv :=
    Functor.toRightDerivedZero_naturality (secRestrict.{u, _, w} R h)
  rw [← cancel_epi (HzeroIso R V).inv, ← assoc, hn, assoc, Iso.inv_hom_id, comp_id]
  exact (Iso.inv_hom_id_assoc (HzeroIso R V) (secRestrict R h)).symm

/-- **The comparison map is natural in the open**, read on a class. -/
theorem Hzero_Hrestrict {U V : Opens X} (h : U ≤ V) (G : SheafOfModules.{w} R)
    (ξ : (Hgroup R V 0 G : Type w)) :
    ConcreteCategory.hom ((HzeroIso R U).hom.app G)
        (ConcreteCategory.hom (Hrestrict R h 0 G) ξ) =
      ConcreteCategory.hom ((secRestrict R h).app G)
        (ConcreteCategory.hom ((HzeroIso R V).hom.app G) ξ) := by
  have happ := congrArg (fun ψ ↦ NatTrans.app ψ G) (HzeroIso_hom_HrestrictNT R h)
  simp only [NatTrans.comp_app] at happ
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
  exact congrArg
    (fun ψ : Hgroup R V 0 G ⟶ (secF R U).obj G ↦ ConcreteCategory.hom ψ ξ) happ

end
