/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/RingCohomologyMapMate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import Preliminaries.MoreOnAlgebra.ComparisonMateDualizing
public import Preliminaries.MoreOnAlgebra.LiftAcyclicComplex
public import Preliminaries.MoreOnAlgebra.Projective.StablyFreeLift
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RingCohomologyMapLocal
public import Preliminaries.Categories.Adjunction.BaseChangeSquareTransport
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit

/-!
# The comparison map as a base change map

For a commutative square of commutative rings, the map `K ⊗ᴸ_R R' ⟶ K ⊗ᴸ_A A'` of [Stacks, Tag
065Z] is the base change map of the adjunctions of derived extension and restriction of scalars.

## Main definitions

* `RingTheory.TorIndependence.totalDerivedExtensionScalarsCompOfEq`: derived extension of scalars
  along a composite.

## Main results

* `RingTheory.TorIndependence.ringHomSquareComparison_app_eq_map`: the statement.

## References

* [Stacks Project, Tag 065Z](https://stacks.math.columbia.edu/tag/065Z)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace RingTheory.TorIndependence

attribute [local instance] HasDerivedCategory.standard

section RingHom

variable {R A R' A' : Type u} [CommRing R] [CommRing A] [CommRing R'] [CommRing A']

/-- If `h ∘ f = c`, then derived extension of scalars along `f` and then along `h` is that along
`c`. -/
abbrev totalDerivedExtensionScalarsCompOfEq (f : R →+* A) (h : A →+* A') (c : R →+* A')
    (hc : h.comp f = c) :
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} f).functor ⋙
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          h).functor ≅
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} c).functor :=
  DCAG.DerivedExtensionScalarsModelComp.compModelIso.{u, u, u, u, u + 1, u + 1, u + 1} f h
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} f).functor
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} f).comparison
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} h).functor
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} h).comparison
    c hc

/-- The isomorphism of derived extensions of scalars along `h ∘ f = c` is compatible with the
comparison maps to the extensions of scalars of complexes. -/
theorem totalDerivedExtensionScalarsCompOfEq_hom_app_comparison (f : R →+* A) (h : A →+* A')
    (c : R →+* A') (hc : h.comp f = c) (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    (totalDerivedExtensionScalarsCompOfEq f h c hc).hom.app (DerivedCategory.Q.obj P) ≫
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          c).comparison.app P =
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          h).functor.map
          ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
            f).comparison.app P) ≫
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          h).comparison.app
          (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (extendScalarsCompInvOfEq.{u, u, u, u} f h c hc) (ComplexShape.up ℤ)).app P) :=
  (DCAG.DerivedExtensionScalarsModelComp.compModelIso_hom_app_comp_comparison.{u, u, u,
    u, u + 1, u + 1, u + 1} f h _ _ _ _ c hc P).trans
    (DCAG.DerivedExtensionScalarsModelComp.compComparisonOfEq_app_eq.{u, u, u, u} f h _ _ _ _
      c hc P)

/-- The transpose `α` of the comparison map is determined by its composite with the units. -/
private theorem map_unit_comp_ringHomSquareComparison (f : R →+* A) (g : R →+* R') (h : A →+* A')
    (i : R' →+* A') (sq : h.comp f = i.comp g) (N : DerivedCategory (ModuleCat.{u} R)) :
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} g).functor.map
          ((totalDerivedExtensionScalarsAdjunction f).unit.app N) ≫
        (ringHomSquareComparison f g h i sq).app
          ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
            f).functor.obj N) =
      (totalDerivedExtensionScalarsAdjunction i).unit.app
          ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
            g).functor.obj N) ≫
        (ModuleCat.restrictScalars.{u} i).mapDerivedCategory.map
          (((mateEquiv (totalDerivedExtensionScalarsAdjunction f)
            (totalDerivedExtensionScalarsAdjunction i)).symm
              (ringHomSquareComparison f g h i sq)).app N) := by
  have := unit_mateEquiv (totalDerivedExtensionScalarsAdjunction f)
    (totalDerivedExtensionScalarsAdjunction i)
    ((mateEquiv (totalDerivedExtensionScalarsAdjunction f)
      (totalDerivedExtensionScalarsAdjunction i)).symm (ringHomSquareComparison f g h i sq)) N
  rwa [Equiv.apply_symm_apply] at this

/-- The transpose of the comparison map is compatible with the comparisons of iterated derived
extensions of scalars with extension of scalars along the composite. -/
private theorem compComparisonOfEq_app_eq (f : R →+* A) (g : R →+* R') (h : A →+* A')
    (i : R' →+* A') (c : R →+* A') (h1 : h.comp f = c) (h2 : i.comp g = c)
    (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    let Tf := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} f
    let Tg := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} g
    let Th := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} h
    let Ti := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} i
    (DCAG.DerivedExtensionScalarsModelComp.compComparisonOfEq.{u, u, u, u}
        g i Tg.functor Tg.comparison Ti.functor Ti.comparison c h2).app P =
      ((mateEquiv (totalDerivedExtensionScalarsAdjunction f)
        (totalDerivedExtensionScalarsAdjunction i)).symm
          (ringHomSquareComparison f g h i (h1.trans h2.symm))).app (DerivedCategory.Q.obj P) ≫
        (DCAG.DerivedExtensionScalarsModelComp.compComparisonOfEq.{u, u, u, u}
          f h Tf.functor Tf.comparison Th.functor Th.comparison c h1).app P := by
  intro Tf Tg Th Ti
  apply ((totalDerivedExtensionScalarsAdjunction i).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp,
    @unit_comp_compComparisonOfEq.{u, u, u, u} R A R' A' _ _ _ _ _ _ _ _ f g h i _ _ c h1 h2
      Tg.functor Th.functor Tg.comparison Th.comparison Tg.isLeftDerived Th.isLeftDerived
      Tf.functor Tf.comparison Ti.functor Ti.comparison Tf.isLeftDerived Ti.isLeftDerived P]
  exact (reassoc_of% map_unit_comp_ringHomSquareComparison f g h i (h1.trans h2.symm)
    (DerivedCategory.Q.obj P)) _

/-- At a K-flat complex, the transpose of the comparison map is the isomorphism of the two iterated
derived extensions of scalars. -/
private theorem mateEquiv_symm_ringHomSquareComparison_app_Q (f : R →+* A) (g : R →+* R')
    (h : A →+* A') (i : R' →+* A') (c : R →+* A') (h1 : h.comp f = c) (h2 : i.comp g = c)
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (hP : CochainComplex.KFlat.{u, u} P) :
    ((mateEquiv (totalDerivedExtensionScalarsAdjunction f)
        (totalDerivedExtensionScalarsAdjunction i)).symm
          (ringHomSquareComparison f g h i (h1.trans h2.symm))).app (DerivedCategory.Q.obj P) =
      ((totalDerivedExtensionScalarsCompOfEq g i c h2).hom ≫
        (totalDerivedExtensionScalarsCompOfEq f h c h1).inv).app (DerivedCategory.Q.obj P) := by
  let Tf := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} f
  let Tg := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} g
  let Th := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} h
  let Ti := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} i
  let Tc := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} c
  have hg : (totalDerivedExtensionScalarsCompOfEq g i c h2).hom.app (DerivedCategory.Q.obj P) ≫
      Tc.comparison.app P = _ :=
    DCAG.DerivedExtensionScalarsModelComp.compModelIso_hom_app_comp_comparison.{u, u, u,
      u, u + 1, u + 1, u + 1} g i Tg.functor Tg.comparison Ti.functor Ti.comparison c h2 P
  have hf : (totalDerivedExtensionScalarsCompOfEq f h c h1).hom.app (DerivedCategory.Q.obj P) ≫
      Tc.comparison.app P = _ :=
    DCAG.DerivedExtensionScalarsModelComp.compModelIso_hom_app_comp_comparison.{u, u, u,
      u, u + 1, u + 1, u + 1} f h Tf.functor Tf.comparison Th.functor Th.comparison c h1 P
  have : IsIso (Tc.comparison.app P) := Tc.comparison_isIso_of_kFlat P hP
  rw [← cancel_mono ((totalDerivedExtensionScalarsCompOfEq f h c h1).hom.app
    (DerivedCategory.Q.obj P) ≫ Tc.comparison.app P), hf,
    ← compComparisonOfEq_app_eq f g h i c h1 h2 P, ← hg]
  simp only [NatTrans.comp_app, Category.assoc]
  rw [← hf, Iso.inv_hom_id_app_assoc]

/-- The map `K ⊗ᴸ_R R' ⟶ K ⊗ᴸ_A A'` of [Stacks, Tag 065Z] is the base change map of the adjunctions
of derived extension and restriction of scalars. -/
theorem ringHomSquareComparison_app_eq_map (f : R →+* A) (g : R →+* R') (h : A →+* A')
    (i : R' →+* A') (c : R →+* A') (h1 : h.comp f = c) (h2 : i.comp g = c)
    (K : DerivedCategory (ModuleCat.{u} A)) :
    (ringHomSquareComparison f g h i (h1.trans h2.symm)).app K =
      DCAG.CategoryTheory.BaseChange.map (totalDerivedExtensionScalarsAdjunction f)
        (totalDerivedExtensionScalarsAdjunction i) (totalDerivedExtensionScalarsCompOfEq g i c h2)
        (totalDerivedExtensionScalarsCompOfEq f h c h1) K := by
  let D := fun {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) ↦
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} φ).functor
  let adjf := totalDerivedExtensionScalarsAdjunction f
  let adji := totalDerivedExtensionScalarsAdjunction i
  let eg := totalDerivedExtensionScalarsCompOfEq g i c h2
  let ef := totalDerivedExtensionScalarsCompOfEq f h c h1
  let α : D g ⋙ D i ⟶ D f ⋙ D h :=
    (mateEquiv adjf adji).symm (ringHomSquareComparison f g h i (h1.trans h2.symm))
  have hα : α = eg.hom ≫ ef.inv := by
    refine Localization.natTrans_ext DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) fun X ↦ ?_
    obtain ⟨P, p, hP, _, hp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u, u} X
    have : IsIso (DerivedCategory.Q.map p) := Localization.inverts DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) p hp
    rw [← cancel_epi ((D g ⋙ D i).map (DerivedCategory.Q.map p)), α.naturality,
      (eg.hom ≫ ef.inv).naturality]
    exact congrArg (· ≫ _)
      (mateEquiv_symm_ringHomSquareComparison_app_Q f g h i c h1 h2 P hP)
  refine DCAG.CategoryTheory.BaseChange.app_eq_map_of_unit adjf adji eg ef _ (fun N ↦ ?_) K
  exact (map_unit_comp_ringHomSquareComparison f g h i (h1.trans h2.symm) N).trans
    (congrArg (fun β : D g ⋙ D i ⟶ D f ⋙ D h ↦ adji.unit.app ((D g).obj N) ≫
      (ModuleCat.restrictScalars.{u} i).mapDerivedCategory.map (β.app N)) hα)

end RingHom

end RingTheory.TorIndependence

end
