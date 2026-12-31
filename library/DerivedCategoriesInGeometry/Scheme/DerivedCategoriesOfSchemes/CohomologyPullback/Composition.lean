/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CohomologyPullback.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.Duality.CompactGeneration
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CohomologyPullback.Basic
import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionOnComplexes
import Preliminaries.DerivedCategories.RightExactHomologyComparison

/-!
# The cohomology sheaves of a derived pullback along a composite

## Main results

* `DCAG.Duality.cohomologyPullbackMap_comp`: the canonical map $(g \circ f)^*H^m(M) \to
  H^m(\mathbf{L}(g \circ f)^*M)$ is the composite of the ones for `g` and for `f`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.10 (1).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace DCAG.Duality

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The maps $\mathbf{L}f^*P \to f^*P$ are compatible with composition, by AxiomMath's
`DCAG.DerivedPullback.Composition.derivedPullbackComparisonOnComplex_comp`. -/
theorem derivedPullbackCounit_comp (P : CochainComplex Z.Modules ℤ) :
    (derivedPullbackCompIso f g).hom.app (DerivedCategory.Q.obj P) ≫
        (derivedPullbackCounit (f ≫ g)).app P =
      (derivedPullback f).map ((derivedPullbackCounit g).app P) ≫
        (derivedPullbackCounit f).app
          (((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
          DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
            (Scheme.Modules.pullbackComp f g) (ComplexShape.up ℤ)).hom.app P) :=
  DCAG.DerivedPullback.Composition.derivedPullbackComparisonOnComplex_comp
    f.toLRSHom.toShHom g.toLRSHom.toShHom P

/-- The maps $f^*H^m(P) \to H^m(f^*P)$ are compatible with composition, by AxiomMath's
`CategoryTheory.Functor.homologyComparison_comp_rightExactHomologyComparison`. -/
theorem homologyMapPullback_comp (m : ℤ) (P : CochainComplex Z.Modules ℤ) :
    (Scheme.Modules.pullbackComp f g).hom.app (P.homology m) ≫
        (homologyMapPullback (f ≫ g) m).app P =
      (Scheme.Modules.pullback f).map ((homologyMapPullback g m).app P) ≫
        (homologyMapPullback f m).app
          (((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
          HomologicalComplex.homologyMap ((Functor.mapHomologicalComplexCompIso
            (Scheme.Modules.pullbackComp f g) (ComplexShape.up ℤ)).hom.app P) m := by
  have h := Functor.homologyComparison_comp_rightExactHomologyComparison
    (Scheme.Modules.pullback g) (Scheme.Modules.pullback f) (Scheme.Modules.pullback (f ≫ g))
    (Scheme.Modules.pullbackComp f g) P m
  have h' : HomologicalComplex.homologyMap
      (Functor.mapHomologicalComplexCompIsoOfIsoRightExactHomologyComparison
        (Scheme.Modules.pullback g) (Scheme.Modules.pullback f) (Scheme.Modules.pullback (f ≫ g))
          (Scheme.Modules.pullbackComp f g) P).hom m ≫
      HomologicalComplex.homologyMap ((Functor.mapHomologicalComplexCompIso
        (Scheme.Modules.pullbackComp f g) (ComplexShape.up ℤ)).hom.app P) m = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_id]
    congr 1
    ext i : 1
    exact (Scheme.Modules.pullbackComp f g).inv_hom_id_app (P.X i)
  have h'' := congrArg (fun k ↦ (Scheme.Modules.pullbackComp f g).hom.app (P.homology m) ≫ k ≫
    HomologicalComplex.homologyMap ((Functor.mapHomologicalComplexCompIso
      (Scheme.Modules.pullbackComp f g) (ComplexShape.up ℤ)).hom.app P) m) h
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc] at h''
  rw [h', Category.comp_id] at h''
  exact h''


/-- The canonical map for `g ∘ f` on a complex `P`, followed by $\mathbf{L}(g \circ f)^*P \to
(g \circ f)^*P$, in terms of the maps for `f` and `g` on complexes. -/
theorem cohomologyPullbackMap_comp_app_Q (m : ℤ) (P : CochainComplex Z.Modules ℤ) :
    ((Scheme.Modules.pullbackComp f g).hom.app _ ≫
        (cohomologyPullbackMap (f ≫ g) m).app (DerivedCategory.Q.obj P)) ≫
      (DerivedCategory.homologyFunctor X.Modules m).map ((derivedPullbackCounit (f ≫ g)).app P) ≫
        (DerivedCategory.homologyFunctorFactors X.Modules m).hom.app _ =
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map
        ((DerivedCategory.homologyFunctorFactors Z.Modules m).hom.app P) ≫
          (homologyMapPullback g m).app P) ≫ (homologyMapPullback f m).app
            (((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
          HomologicalComplex.homologyMap ((Functor.mapHomologicalComplexCompIso
            (Scheme.Modules.pullbackComp f g) (ComplexShape.up ℤ)).hom.app P) m := by
  have e1 := cohomologyPullbackMap_app_Q (f ≫ g) m P
  have e4 := homologyMapPullback_comp f g m P
  have e8 := (Scheme.Modules.pullbackComp f g).hom.naturality
    ((DerivedCategory.homologyFunctorFactors Z.Modules m).hom.app P)
  refine (Category.assoc _ _ _).trans ((congrArg _ e1).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e8.symm).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg _ e4).trans ?_)
  rw [Functor.map_comp, Category.assoc]
  rfl

/-- The diagram of `DCAG.Duality.map_cohomologyPullbackMap_comp_app_Q`. -/
private theorem comp_eq_of_squares {C : Type*} [Category C]
    {A₀ A₁ A₂ A₃ A₄ B₁ B₂ B₃ D₁ D₂ D₃ : C} (a : A₀ ⟶ A₁) {b : A₁ ⟶ A₂} {c : A₂ ⟶ A₃}
    {p : A₃ ⟶ A₄} {q : A₄ ⟶ D₃} {r : A₂ ⟶ B₂} {p' : B₂ ⟶ B₃} {i : B₃ ⟶ A₄} {l : A₁ ⟶ B₁}
    {b' : B₁ ⟶ B₂} {q' : B₃ ⟶ D₂} {i' : D₂ ⟶ D₃} {k : B₁ ⟶ D₁} {v : D₁ ⟶ D₂}
    (h₁ : c ≫ p = r ≫ p' ≫ i) (h₂ : b ≫ r = l ≫ b') (h₃ : i ≫ q = q' ≫ i')
    (h₄ : b' ≫ p' ≫ q' = k ≫ v) :
    (a ≫ b ≫ c) ≫ p ≫ q = (a ≫ l ≫ k) ≫ v ≫ i' := by
  have h₁' := h₁ =≫ q
  have h₄' := h₄ =≫ i'
  simp only [Category.assoc] at h₁' h₄' ⊢
  rw [h₁', reassoc_of% h₂, h₃, h₄']

/-- The composite of the canonical maps for `g` and for `f` on a complex `P`, followed by
$\mathbf{L}(g \circ f)^*P \to (g \circ f)^*P$, in terms of the maps for `f` and `g` on complexes. -/
theorem map_cohomologyPullbackMap_comp_app_Q (m : ℤ) (P : CochainComplex Z.Modules ℤ) :
    ((Scheme.Modules.pullback f).map ((cohomologyPullbackMap g m).app (DerivedCategory.Q.obj P)) ≫
        (cohomologyPullbackMap f m).app ((derivedPullback g).obj (DerivedCategory.Q.obj P)) ≫
          (DerivedCategory.homologyFunctor X.Modules m).map
            ((derivedPullbackCompIso f g).hom.app (DerivedCategory.Q.obj P))) ≫
      (DerivedCategory.homologyFunctor X.Modules m).map ((derivedPullbackCounit (f ≫ g)).app P) ≫
        (DerivedCategory.homologyFunctorFactors X.Modules m).hom.app _ =
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map
        ((DerivedCategory.homologyFunctorFactors Z.Modules m).hom.app P) ≫
          (homologyMapPullback g m).app P) ≫ (homologyMapPullback f m).app
            (((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
          HomologicalComplex.homologyMap ((Functor.mapHomologicalComplexCompIso
            (Scheme.Modules.pullbackComp f g) (ComplexShape.up ℤ)).hom.app P) m := by
  let H (T : Scheme.{u}) := DerivedCategory.homologyFunctor T.Modules m
  have h₁ := ((H X).map_comp _ _).symm.trans (((H X).congr_map
    (derivedPullbackCounit_comp f g P)).trans (((H X).map_comp _ _).trans
      (congrArg _ ((H X).map_comp _ _))))
  refine (comp_eq_of_squares _ h₁
    ((cohomologyPullbackMap f m).naturality ((derivedPullbackCounit g).app P)).symm
      ((DerivedCategory.homologyFunctorFactors X.Modules m).hom.naturality _)
        (cohomologyPullbackMap_app_Q f m _)).trans ?_
  refine congrArg (· ≫ _) (Eq.trans ?_
    (congrArg (Scheme.Modules.pullback f).map (cohomologyPullbackMap_app_Q g m P)))
  exact (((Scheme.Modules.pullback f).map_comp _ _).trans
    (congrArg _ ((Scheme.Modules.pullback f).map_comp _ _))).symm

/-- The canonical map $(g \circ f)^*H^m(M) \to H^m(\mathbf{L}(g \circ f)^*M)$ is the composite
$f^*g^*H^m(M) \to f^*H^m(\mathbf{L}g^*M) \to H^m(\mathbf{L}f^*\mathbf{L}g^*M)$. -/
theorem cohomologyPullbackMap_comp (m : ℤ) (M : DerivedCategory Z.Modules) :
    (Scheme.Modules.pullbackComp f g).hom.app
        ((DerivedCategory.homologyFunctor Z.Modules m).obj M) ≫
        (cohomologyPullbackMap (f ≫ g) m).app M =
      (Scheme.Modules.pullback f).map ((cohomologyPullbackMap g m).app M) ≫
        (cohomologyPullbackMap f m).app ((derivedPullback g).obj M) ≫
          (DerivedCategory.homologyFunctor X.Modules m).map
            ((derivedPullbackCompIso f g).hom.app M) := by
  obtain ⟨P, hP, ⟨e⟩⟩ := exists_kFlat_iso M
  let τ : DerivedCategory.homologyFunctor Z.Modules m ⋙ Scheme.Modules.pullback g ⋙
      Scheme.Modules.pullback f ⟶ derivedPullback (f ≫ g) ⋙
        DerivedCategory.homologyFunctor X.Modules m :=
    Functor.whiskerLeft _ (Scheme.Modules.pullbackComp f g).hom ≫ cohomologyPullbackMap (f ≫ g) m
  let τ' : DerivedCategory.homologyFunctor Z.Modules m ⋙ Scheme.Modules.pullback g ⋙
      Scheme.Modules.pullback f ⟶ derivedPullback (f ≫ g) ⋙
        DerivedCategory.homologyFunctor X.Modules m :=
    Functor.whiskerRight (cohomologyPullbackMap g m) (Scheme.Modules.pullback f) ≫
      Functor.whiskerLeft (derivedPullback g) (cohomologyPullbackMap f m) ≫
        Functor.whiskerRight (derivedPullbackCompIso f g).hom
          (DerivedCategory.homologyFunctor X.Modules m)
  suffices h : τ.app (DerivedCategory.Q.obj P) = τ'.app (DerivedCategory.Q.obj P) by
    have h1 := τ.naturality e.inv
    rw [h, τ'.naturality e.inv] at h1
    exact ((cancel_mono _).1 h1).symm
  have hc := isIso_derivedPullbackCounit_app (f ≫ g) hP
  have hc1 := ((DerivedCategory.homologyFunctor X.Modules m).mapIso
    (@asIso _ _ _ _ _ hc)).isIso_hom
  have hc2 : IsIso ((DerivedCategory.homologyFunctor X.Modules m).map
      ((derivedPullbackCounit (f ≫ g)).app P) ≫
        (DerivedCategory.homologyFunctorFactors X.Modules m).hom.app _) :=
    IsIso.comp_isIso' hc1 inferInstance
  have hm := @IsIso.mono_of_iso _ _ _ _ _ hc2
  exact (@cancel_mono _ _ _ _ _ _ hm _ _).1 ((cohomologyPullbackMap_comp_app_Q f g m P).trans
    (map_cohomologyPullbackMap_comp_app_Q f g m P).symm)

end DCAG.Duality
