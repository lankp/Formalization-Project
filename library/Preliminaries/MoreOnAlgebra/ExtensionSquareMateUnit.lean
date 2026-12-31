/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/ExtensionSquareMateUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.BridgeA.Basic
public import Preliminaries.MoreOnAlgebra.Dualizing.BaseChangeComparison
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMate

/-!
# The unit identity behind the mate of the base-change square, at four arbitrary models

For the square `R → A → A'`, `R → R' → A'` of commutative rings and a model of derived extension of
scalars along each edge, the unit along `R' → A'` and the base change of the unit along `R → A`
agree under the comparisons of [stacks 065Z].

## Main results

* `DCAG.DerivedExtensionScalarsModelComp.compComparisonOfEq_app_eq` — the composite
  comparison of two models at a cochain complex is the second model applied to the first model's
  comparison, followed by the second model's comparison and the localization of the degreewise
  composition isomorphism.
* `RingTheory.TorIndependence.unit_comp_derivedBaseChangeComparison_fst_complex` — the module
  level identity `RingTheory.TorIndependence.unit_comp_derivedBaseChangeComparison_fst`, read
  degreewise on a cochain complex.
* `RingTheory.TorIndependence.unit_comp_compComparisonOfEq` — at the class of a cochain complex
  `P` of `R`-modules, the unit of [stacks 0GMT] along `R' → A'` at `L_g P`, followed by the
  restriction of the composite comparison along `R → R' → A'`, equals `L_g` of the unit along
  `R → A`, then the comparison of [stacks 065Z], then the restriction of the composite comparison
  along `R → A → A'`.
* `RingTheory.TorIndependence.modelSquareIso_mate_eq` — the mate of the square isomorphism of four
  models is the comparison of [stacks 065Z].

## References

* [Stacks Project, Tag 065Z](https://stacks.math.columbia.edu/tag/065Z)
* [Stacks Project, Tag 0661](https://stacks.math.columbia.edu/tag/0661)
* [Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open CochainComplex.DerivedExtensionScalars
open scoped ChangeOfRings

namespace DCAG.DerivedExtensionScalarsModelComp

universe u₁ u₂ u₃ v w₁ w₂ w₃

attribute [local instance] Dualizing.extendScalarsAdditiveOfRingHom
attribute [local instance_reducible] CochainComplex.extendScalarsLarge

variable {R : Type u₁} {A : Type u₂} {B : Type u₃} [CommRing R] [CommRing A] [CommRing B]
  [HasDerivedCategory.{w₃} (ModuleCat.{max v u₁ u₂ u₃} B)]
  [HasDerivedCategory.{w₁} (ModuleCat.{max v u₁ u₂ u₃} R)]
  [HasDerivedCategory.{w₂} (ModuleCat.{max v u₁ u₂ u₃} A)]
  (f : R →+* A) (g : A →+* B)
  (F : DerivedCategory (ModuleCat.{max v u₁ u₂ u₃} R) ⥤
    DerivedCategory (ModuleCat.{max v u₁ u₂ u₃} A))
  (α : DerivedCategory.Q ⋙ F ⟶
    (ModuleCat.extendScalars.{u₁, u₂, max v u₁ u₂ u₃} f).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (G : DerivedCategory (ModuleCat.{max v u₁ u₂ u₃} A) ⥤
    DerivedCategory (ModuleCat.{max v u₁ u₂ u₃} B))
  (β : DerivedCategory.Q ⋙ G ⟶
    (ModuleCat.extendScalars.{u₂, u₃, max v u₁ u₂ u₃} g).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)

/-- The composite comparison `compComparisonOfEq` of two models of derived extension of scalars,
at a cochain complex `P`: `G` applied to the comparison `α` at `P`, followed by the comparison `β`
at the extension of `P` along `f` and the localization of the degreewise composition isomorphism
along `g.comp f = h`. -/
theorem compComparisonOfEq_app_eq (h : R →+* B) (hfg : g.comp f = h)
    (P : CochainComplex (ModuleCat.{max v u₁ u₂ u₃} R) ℤ) :
    (compComparisonOfEq f g F α G β h hfg).app P =
      G.map (α.app P) ≫
        β.app (((ModuleCat.extendScalars.{u₁, u₂, max v u₁ u₂ u₃} f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (RingTheory.TorIndependence.extendScalarsCompInvOfEq.{u₁, u₂, u₃, v} f g h hfg)
          (ComplexShape.up ℤ)).app P) := by
  subst hfg
  simp [compComparisonOfEq, RingTheory.TorIndependence.extendScalarsCompInvOfEq]
  rfl

end DCAG.DerivedExtensionScalarsModelComp

namespace RingTheory.TorIndependence

universe uR uA uRp v

attribute [local instance] Dualizing.extendScalarsAdditiveOfRingHom
attribute [local instance_reducible] CochainComplex.extendScalarsLarge

variable {R : Type uR} {A : Type uA} {R' : Type uRp} {A' : Type (max uA uRp)}
  [CommRing R] [CommRing A] [CommRing R'] [CommRing A']
  [HasDerivedCategory.{max v uR uA uRp + 1} (ModuleCat.{max v uR uA uRp} R)]
  [HasDerivedCategory.{max v uR uA uRp + 1} (ModuleCat.{max v uR uA uRp} A)]
  [HasDerivedCategory.{max v uR uA uRp + 1} (ModuleCat.{max v uR uA uRp} R')]
  [HasDerivedCategory.{max v uR uA uRp + 1} (ModuleCat.{max v uR uA uRp} A')]
  (f : R →+* A) (g : R →+* R') (h : A →+* A') (i : R' →+* A')
  [(ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} g).IsLeftAdjoint]
  [(ModuleCat.extendScalars.{uA, max uA uRp, max v uR uA uRp} h).IsLeftAdjoint]
  (hc : R →+* A') (h1 : h.comp f = hc) (h2 : i.comp g = hc)
  (L_g : DerivedCategory (ModuleCat.{max v uR uA uRp} R) ⥤
    DerivedCategory (ModuleCat.{max v uR uA uRp} R'))
  (L_h : DerivedCategory (ModuleCat.{max v uR uA uRp} A) ⥤
    DerivedCategory (ModuleCat.{max v uR uA uRp} A'))
  (alpha_g : DerivedCategory.Q (C := ModuleCat.{max v uR uA uRp} R) ⋙ L_g ⟶
    (ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} g).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (alpha_h : DerivedCategory.Q (C := ModuleCat.{max v uR uA uRp} A) ⋙ L_h ⟶
    (ModuleCat.extendScalars.{uA, max uA uRp, max v uR uA uRp} h).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [hLg : L_g.IsLeftDerivedFunctor alpha_g
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} R) (ComplexShape.up ℤ))]
  [hLh : L_h.IsLeftDerivedFunctor alpha_h
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} A) (ComplexShape.up ℤ))]

include h1 h2 in
/-- `RingTheory.TorIndependence.unit_comp_derivedBaseChangeComparison_fst` degreewise on a cochain
complex `P`: the unit of extension--restriction along `i` at the extension of `P` along `g`,
followed by the restriction of the composition isomorphism along `R → R' → A'`, equals the
extension along `g` of the unit along `f`, followed by the first component of
`RingTheory.TorIndependence.derivedBaseChangeComparison` and the restriction of the composition
isomorphism along `R → A → A'`. -/
theorem unit_comp_derivedBaseChangeComparison_fst_complex
    (P : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) :
    ((ModuleCat.extendRestrictScalarsAdj.{max v uR uRp, uRp, max uA uRp} i).mapHomologicalComplex
            (ComplexShape.up ℤ)).unit.app
          (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} g).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P) ≫
        ((ModuleCat.restrictScalars.{max v uR uA uRp} i).mapHomologicalComplex
            (ComplexShape.up ℤ)).map
          ((NatTrans.mapHomologicalComplex
            (extendScalarsCompInvOfEq.{uR, uRp, max uA uRp, max v uA} g i hc h2)
            (ComplexShape.up ℤ)).app P) =
      ((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} g).mapHomologicalComplex
            (ComplexShape.up ℤ)).map
          (((ModuleCat.extendRestrictScalarsAdj.{max v uR uRp, uR, uA} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).unit.app P) ≫
        (NatTrans.mapHomologicalComplex
            (derivedBaseChangeComparison.{uR, uA, uRp, max uA uRp, v} f g h i (h1.trans h2.symm)
              L_g L_h alpha_g alpha_h).1 (ComplexShape.up ℤ)).app
          (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P) ≫
        ((ModuleCat.restrictScalars.{max v uR uA uRp} i).mapHomologicalComplex
            (ComplexShape.up ℤ)).map
          ((NatTrans.mapHomologicalComplex
            (extendScalarsCompInvOfEq.{uR, uA, max uA uRp, max v uRp} f h hc h1)
            (ComplexShape.up ℤ)).app P) :=
  HomologicalComplex.hom_ext _ _ (fun n ↦
    unit_comp_derivedBaseChangeComparison_fst.{uR, uA, uRp, max uA uRp, v} f g h i hc h1 h2
      L_g L_h alpha_g alpha_h (P.X n))

variable
  (L_f : DerivedCategory (ModuleCat.{max v uR uA uRp} R) ⥤
    DerivedCategory (ModuleCat.{max v uR uA uRp} A))
  (alpha_f : DerivedCategory.Q (C := ModuleCat.{max v uR uA uRp} R) ⋙ L_f ⟶
    (ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} f).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (L_i : DerivedCategory (ModuleCat.{max v uR uA uRp} R') ⥤
    DerivedCategory (ModuleCat.{max v uR uA uRp} A'))
  (alpha_i : DerivedCategory.Q (C := ModuleCat.{max v uR uA uRp} R') ⋙ L_i ⟶
    (ModuleCat.extendScalars.{uRp, max uA uRp, max v uR uA uRp} i).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [hLf : L_f.IsLeftDerivedFunctor alpha_f
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} R) (ComplexShape.up ℤ))]
  [hLi : L_i.IsLeftDerivedFunctor alpha_i
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} R') (ComplexShape.up ℤ))]

omit [HasDerivedCategory.{max v uR uA uRp + 1} (ModuleCat.{max v uR uA uRp} A)]
  [(ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} g).IsLeftAdjoint]
  [L_g.IsLeftDerivedFunctor alpha_g
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} R) (ComplexShape.up ℤ))] in
/-- The unit along `i` at `L_g P`, followed by the restriction of the comparisons, is the
localization of the unit of complexes at the extension of `P` along `g`. -/
private theorem unit_comp_comparison_eq_Q_map (P : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ)
    {Y : CochainComplex (ModuleCat.{max v uR uA uRp} A') ℤ}
    (c : ((ModuleCat.extendScalars.{uRp, max uA uRp, max v uR uA uRp} i).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
        g).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj P) ⟶ Y) :
    (derivedExtensionScalarsAdjunction.{uRp, max uA uRp, max v uR} i L_i alpha_i).unit.app
          (L_g.obj (DerivedCategory.Q.obj P)) ≫
        (ModuleCat.restrictScalars.{max v uR uA uRp} i).mapDerivedCategory.map
          (L_i.map (alpha_g.app P) ≫ alpha_i.app
            (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} g).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj P) ≫ DerivedCategory.Q.map c) =
      alpha_g.app P ≫ DerivedCategory.Q.map
        (((ModuleCat.extendRestrictScalarsAdj.{max v uR uRp, uRp, max uA uRp}
            i).mapHomologicalComplex (ComplexShape.up ℤ)).unit.app
              (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} g).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj P) ≫
          ((ModuleCat.restrictScalars.{max v uR uA uRp} i).mapHomologicalComplex
            (ComplexShape.up ℤ)).map c) ≫
        (ModuleCat.restrictScalars.{max v uR uA uRp} i).mapDerivedCategoryFactors.inv.app Y := by
  have hq :=
    (ModuleCat.restrictScalars.{max v uR uA uRp} i).mapDerivedCategoryFactors.inv.naturality c
  dsimp only [Functor.comp_map, Functor.comp_obj] at hq
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  dsimp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map]
  slice_lhs 1 2 => rw [Adjunction.unit_naturality]
  slice_lhs 2 3 => rw [derivedExtensionScalarsAdjunction_unit_app.{uRp, max uA uRp, max v uR}
    i L_i alpha_i (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} g).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj P)]
  simp only [Category.assoc]
  slice_lhs 3 4 => rw [← hq]
  slice_lhs 2 3 => rw [← CategoryTheory.Functor.map_comp]

omit [(ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} g).IsLeftAdjoint]
  [(ModuleCat.extendScalars.{uA, max uA uRp, max v uR uA uRp} h).IsLeftAdjoint] in
include h1 h2 in
/-- The comparison of [stacks 065Z] at the extension of `P` along `f`, followed by the restriction
of the comparison along `h`, by the comparison of complexes. -/
private theorem derivedBaseChangeComparison_app_comp_map_eq
    (P : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) :
    (derivedBaseChangeComparison.{uR, uA, uRp, max uA uRp, v} f g h i
          (h1.trans h2.symm) L_g L_h alpha_g alpha_h).2.1.app
      (DerivedCategory.Q.obj
        (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P)) ≫
      (ModuleCat.restrictScalars.{max v uR uA uRp} i).mapDerivedCategory.map
        (alpha_h.app (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp}
          f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) =
    (L_g.map ((ModuleCat.restrictScalars.{max v uR uA uRp}
            f).mapDerivedCategoryFactors.hom.app
          (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P)) ≫
        alpha_g.app (((ModuleCat.restrictScalars.{max v uR uA uRp}
            f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P)) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (derivedBaseChangeComparison.{uR, uA, uRp, max uA uRp, v} f g h i (h1.trans h2.symm)
            L_g L_h alpha_g alpha_h).1 (ComplexShape.up ℤ)).app
          (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P))) ≫
      (ModuleCat.restrictScalars.{max v uR uA uRp} i).mapDerivedCategoryFactors.inv.app
        (((ModuleCat.extendScalars.{uA, max uA uRp, max v uR uA uRp} h).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj
          (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P)) := by
  rw [← derivedBaseChangeComparison_snd_app_comp_counit.{uR, uA, uRp, max uA uRp, v}
    f g h i (h1.trans h2.symm) L_g L_h alpha_g alpha_h
      (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} f).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj P)]
  simp

omit [(ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} g).IsLeftAdjoint]
  [(ModuleCat.extendScalars.{uA, max uA uRp, max v uR uA uRp} h).IsLeftAdjoint] in
include h1 h2 in
/-- The image under `L_g` of the unit along `f`, followed by the comparison of [stacks 065Z] and
the restriction of the comparisons, is the localization of a map of complexes. -/
private theorem map_unit_comp_comparison_eq_Q_map
    (P : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ)
    {Y : CochainComplex (ModuleCat.{max v uR uA uRp} A') ℤ}
    (c : ((ModuleCat.extendScalars.{uA, max uA uRp, max v uR uA uRp} h).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp}
        f).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj P) ⟶ Y) :
    L_g.map ((derivedExtensionScalarsAdjunction.{uR, uA, max v uRp} f L_f alpha_f).unit.app
          (DerivedCategory.Q.obj P)) ≫
        (derivedBaseChangeComparison.{uR, uA, uRp, max uA uRp, v} f g h i (h1.trans h2.symm)
              L_g L_h alpha_g alpha_h).2.1.app (L_f.obj (DerivedCategory.Q.obj P)) ≫
          (ModuleCat.restrictScalars.{max v uR uA uRp} i).mapDerivedCategory.map
            (L_h.map (alpha_f.app P) ≫ alpha_h.app
              (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} f).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj P) ≫ DerivedCategory.Q.map c) =
      alpha_g.app P ≫ DerivedCategory.Q.map
        (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} g).mapHomologicalComplex
            (ComplexShape.up ℤ)).map
          (((ModuleCat.extendRestrictScalarsAdj.{max v uR uRp, uR, uA} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).unit.app P) ≫
          (NatTrans.mapHomologicalComplex
            (derivedBaseChangeComparison.{uR, uA, uRp, max uA uRp, v} f g h i (h1.trans h2.symm)
              L_g L_h alpha_g alpha_h).1 (ComplexShape.up ℤ)).app
                (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} f).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj P) ≫
          ((ModuleCat.restrictScalars.{max v uR uA uRp} i).mapHomologicalComplex
            (ComplexShape.up ℤ)).map c) ≫
        (ModuleCat.restrictScalars.{max v uR uA uRp} i).mapDerivedCategoryFactors.inv.app Y := by
  have hnatC := (derivedBaseChangeComparison.{uR, uA, uRp, max uA uRp, v} f g h i (h1.trans h2.symm)
              L_g L_h alpha_g alpha_h).2.1.naturality (alpha_f.app P)
  have hnatg := alpha_g.naturality
    (((ModuleCat.extendRestrictScalarsAdj.{max v uR uRp, uR, uA} f).mapHomologicalComplex
      (ComplexShape.up ℤ)).unit.app P)
  have hq :=
    (ModuleCat.restrictScalars.{max v uR uA uRp} i).mapDerivedCategoryFactors.inv.naturality c
  dsimp only [Functor.comp_map, Functor.comp_obj] at hnatC hnatg hq
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  dsimp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map]
  slice_lhs 2 3 => rw [← hnatC]
  slice_lhs 1 2 => rw [← CategoryTheory.Functor.map_comp,
    derivedExtensionScalarsAdjunction_unit_app.{uR, uA, max v uRp} f L_f alpha_f P,
    CategoryTheory.Functor.map_comp]
  slice_lhs 3 4 => rw [derivedBaseChangeComparison_app_comp_map_eq f g h i hc h1 h2
    L_g L_h alpha_g alpha_h P]
  simp only [Category.assoc]
  slice_lhs 2 3 => rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app]
  dsimp only [Functor.comp_obj, Functor.id_obj]
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  slice_lhs 1 2 => rw [hnatg]
  slice_lhs 4 5 => rw [← hq]
  slice_lhs 2 3 => rw [← CategoryTheory.Functor.map_comp]
  slice_lhs 2 3 => rw [← CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  dsimp only [Functor.id_obj]

include h1 h2 in
/-- At the class of a cochain complex `P` of `R`-modules, the unit of [stacks 0GMT] along `i` at
`L_g P`, followed by the restriction of the composite comparison along `R → R' → A'`, equals
`L_g` of the unit along `f`, then the comparison of [stacks 065Z], then the restriction of the
composite comparison along `R → A → A'`. -/
theorem unit_comp_compComparisonOfEq (P : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) :
    (derivedExtensionScalarsAdjunction.{uRp, max uA uRp, max v uR} i L_i alpha_i).unit.app
          (L_g.obj (DerivedCategory.Q.obj P)) ≫
        (ModuleCat.restrictScalars.{max v uR uA uRp} i).mapDerivedCategory.map
          ((DCAG.DerivedExtensionScalarsModelComp.compComparisonOfEq.{uR, uRp, max uA uRp,
            max v uA} g i L_g alpha_g L_i alpha_i hc h2).app P) =
      L_g.map ((derivedExtensionScalarsAdjunction.{uR, uA, max v uRp} f L_f alpha_f).unit.app
            (DerivedCategory.Q.obj P)) ≫
        (derivedBaseChangeComparison.{uR, uA, uRp, max uA uRp, v} f g h i (h1.trans h2.symm)
            L_g L_h alpha_g alpha_h).2.1.app (L_f.obj (DerivedCategory.Q.obj P)) ≫
          (ModuleCat.restrictScalars.{max v uR uA uRp} i).mapDerivedCategory.map
            ((DCAG.DerivedExtensionScalarsModelComp.compComparisonOfEq.{uR, uA, max uA uRp,
              max v uRp} f h L_f alpha_f L_h alpha_h hc h1).app P) := by
  have hAR := DCAG.DerivedExtensionScalarsModelComp.compComparisonOfEq_app_eq.{uR, uRp,
    max uA uRp, max v uA} g i L_g alpha_g L_i alpha_i hc h2 P
  have hAL := DCAG.DerivedExtensionScalarsModelComp.compComparisonOfEq_app_eq.{uR, uA,
    max uA uRp, max v uRp} f h L_f alpha_f L_h alpha_h hc h1 P
  rw [hAR, hAL]
  refine (unit_comp_comparison_eq_Q_map g i L_g alpha_g L_i alpha_i P _).trans (Eq.trans ?_
    (map_unit_comp_comparison_eq_Q_map f g h i hc h1 h2 L_g L_h alpha_g alpha_h L_f alpha_f P
      _).symm)
  rw [unit_comp_derivedBaseChangeComparison_fst_complex.{uR, uA, uRp, v} f g h i hc h1 h2
    L_g L_h alpha_g alpha_h P]

omit [(ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} g).IsLeftAdjoint]
  [(ModuleCat.extendScalars.{uA, max uA uRp, max v uR uA uRp} h).IsLeftAdjoint] in
include h1 h2 in
/-- The inverse of the square isomorphism of models carries the composite comparison along
`R → A → A'` to the one along `R → R' → A'`. -/
private theorem modelSquareIso_inv_app_comp_comparison
    (P : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) :
    (DCAG.DerivedExtensionScalarsModelComp.modelSquareIso.{uR, uA, uRp, v} f h g i hc h1 h2
        L_f alpha_f L_h alpha_h L_g alpha_g L_i alpha_i
        (hF := hLf) (hG := hLh) (hF' := hLg) (hG' := hLi)).inv.app (DerivedCategory.Q.obj P) ≫
        (DCAG.DerivedExtensionScalarsModelComp.compComparisonOfEq.{uR, uA, max uA uRp, max v uRp}
          f h L_f alpha_f L_h alpha_h hc h1).app P =
      (DCAG.DerivedExtensionScalarsModelComp.compComparisonOfEq.{uR, uRp, max uA uRp, max v uA}
        g i L_g alpha_g L_i alpha_i hc h2).app P := by
  rw [← DCAG.DerivedExtensionScalarsModelComp.modelSquareIso_hom_app_comp_comparison.{uR, uA, uRp,
      v} f h g i hc h1 h2 L_f alpha_f L_h alpha_h L_g alpha_g L_i alpha_i
      (hF := hLf) (hG := hLh) (hF' := hLg) (hG' := hLi) P, ← Category.assoc, ← NatTrans.comp_app,
    Iso.inv_hom_id, NatTrans.id_app, Category.id_comp]

include h1 h2 in
/-- The inverse of the square isomorphism of models is the conjugate of the square of restrictions
of scalars. -/
private theorem modelSquareIso_inv_eq_conjugateEquiv_symm :
    (DCAG.DerivedExtensionScalarsModelComp.modelSquareIso.{uR, uA, uRp, v} f h g i hc h1 h2
        L_f alpha_f L_h alpha_h L_g alpha_g L_i alpha_i
        (hF := hLf) (hG := hLh) (hF' := hLg) (hG' := hLi)).inv =
      (conjugateEquiv
        ((derivedExtensionScalarsAdjunction.{uR, uA, max v uRp} f L_f alpha_f).comp
          (derivedExtensionScalarsAdjunction.{uA, max uA uRp, max v uR} h L_h alpha_h))
        ((derivedExtensionScalarsAdjunction.{uR, uRp, max v uA} g L_g alpha_g).comp
          (derivedExtensionScalarsAdjunction.{uRp, max uA uRp, max v uR} i L_i alpha_i))).symm
        (restrictSquareDerivedIso.{uR, uA, uRp, max uA uRp, v} f g h i (h1.trans h2.symm)).hom := by
  refine DCAG.DerivedExtensionScalarsModelComp.comp_hom_ext.{uR, uA, max uA uRp, max v uRp}
    f h L_f alpha_f L_h alpha_h (hFld := hLf) (hGld := hLh) hc h1 _ _ _ fun P ↦ ?_
  refine (((derivedExtensionScalarsAdjunction.{uR, uRp, max v uA} g L_g alpha_g).comp
    (derivedExtensionScalarsAdjunction.{uRp, max uA uRp, max v uR}
      i L_i alpha_i)).homEquiv _ _).injective ?_
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc,
    ← CategoryTheory.Functor.map_comp, modelSquareIso_inv_app_comp_comparison,
    ← unit_conjugateEquiv_symm, Adjunction.comp_unit_app, Adjunction.comp_unit_app]
  simp only [CategoryTheory.Functor.comp_map, Category.assoc]
  have hbeta := congrArg (fun z ↦
      (derivedExtensionScalarsAdjunction.{uR, uA, max v uRp} f L_f alpha_f).unit.app
        (DerivedCategory.Q.obj P) ≫ z ≫ (ModuleCat.restrictScalars.{max v uR uA uRp}
          g).mapDerivedCategory.map ((ModuleCat.restrictScalars.{max v uR uA uRp}
            i).mapDerivedCategory.map
          ((DCAG.DerivedExtensionScalarsModelComp.compComparisonOfEq.{uR, uA, max uA uRp,
            max v uRp} f h L_f alpha_f L_h alpha_h hc h1).app P)))
    (unit_comp_derivedBaseChangeComparison.{uR, uA, uRp, max uA uRp, v} f g h i
      (h1.trans h2.symm) L_g L_h alpha_g alpha_h (L_f.obj (DerivedCategory.Q.obj P)))
  simp only [Category.assoc] at hbeta
  refine Eq.trans ?_ hbeta
  dsimp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map]
  slice_rhs 1 2 => rw [← Adjunction.unit_naturality]
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp]
  exact congrArg (fun z ↦
    (derivedExtensionScalarsAdjunction.{uR, uRp, max v uA} g L_g alpha_g).unit.app
      (DerivedCategory.Q.obj P) ≫
    (ModuleCat.restrictScalars.{max v uR uA uRp} g).mapDerivedCategory.map z)
    (unit_comp_compComparisonOfEq f g h i hc h1 h2 L_g L_h alpha_g alpha_h L_f alpha_f
      L_i alpha_i P)

include h1 h2 in
/-- The mate of the square isomorphism of models, along the adjunctions of [stacks 0GMT] at `f` and
`i`, is the comparison of [stacks 065Z]. -/
theorem modelSquareIso_mate_eq :
    mateEquiv
        (derivedExtensionScalarsAdjunction.{uR, uA, max v uRp} f L_f alpha_f)
        (derivedExtensionScalarsAdjunction.{uRp, max uA uRp, max v uR} i L_i alpha_i)
        (TwoSquare.mk _ _ _ _
          (DCAG.DerivedExtensionScalarsModelComp.modelSquareIso.{uR, uA, uRp, v} f h g i hc h1 h2
          L_f alpha_f L_h alpha_h L_g alpha_g L_i alpha_i
            (hF := hLf) (hG := hLh) (hF' := hLg) (hG' := hLi)).inv) =
      TwoSquare.mk _ _ _ _
        (derivedBaseChangeComparison.{uR, uA, uRp, max uA uRp, v} f g h i (h1.trans h2.symm)
          L_g L_h alpha_g alpha_h).2.1 := by
  rw [← derivedBaseChangeMate_eq]
  refine (mateEquiv
    (derivedExtensionScalarsAdjunction.{uA, max uA uRp, max v uR} h L_h alpha_h)
    (derivedExtensionScalarsAdjunction.{uR, uRp, max v uA} g L_g alpha_g)).injective ?_
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  refine Eq.trans (iterated_mateEquiv_conjugateEquiv
    (derivedExtensionScalarsAdjunction.{uR, uA, max v uRp} f L_f alpha_f)
    (derivedExtensionScalarsAdjunction.{uRp, max uA uRp, max v uR} i L_i alpha_i)
    (derivedExtensionScalarsAdjunction.{uR, uRp, max v uA} g L_g alpha_g)
    (derivedExtensionScalarsAdjunction.{uA, max uA uRp, max v uR} h L_h alpha_h) _) ?_
  exact (Equiv.eq_symm_apply _).mp (modelSquareIso_inv_eq_conjugateEquiv_symm f g h i hc h1 h2
    L_g L_h alpha_g alpha_h L_f alpha_f L_i alpha_i)

end RingTheory.TorIndependence
