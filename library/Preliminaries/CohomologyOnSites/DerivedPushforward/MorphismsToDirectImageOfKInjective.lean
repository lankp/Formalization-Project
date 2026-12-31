/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/
LerayForUnboundedGlobalSectionsOfToposHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPullback.CompositionOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedPushforward.DerivedAdjunctionOfToposHom
public import Preliminaries.DifferentialGradedAlgebra.Cohomology
import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
import Preliminaries.ModulesOnSites.TensorUnit
import Preliminaries.MoreOnAlgebra.HomComplex.RHom

/-!
# Morphisms into the direct image of a K-injective complex

Let `f : X ⟶ Y` be a morphism of ringed topoi, `I` a K-injective complex of `𝒪_X`-modules and `P`
a complex of `𝒪_Y`-modules at which `Lf^* ⟶ f^*` is an isomorphism, for instance `𝒪_Y[0]`. The
morphisms `P ⟶ f_* I` in the homotopy category are the morphisms in the derived category. Hence
they do not change when `f_* I` is replaced by a K-injective resolution.

## Main results

* `bijective_qh_map_pushforward_of_isKInjective`: `Hom(P, f_* I)` is the same in the homotopy
  category and in the derived category.
* `bijective_postcomp_quotient_shift_of_isKInjective`: `Hom(P, f_* I⟦n⟧) = Hom(P, J⟦n⟧)` for a
  K-injective resolution `f_* I ⟶ J`.
* `isIso_derivedPullbackComparison_app_single_unit`: `Lf^* ⟶ f^*` is an isomorphism at `𝒪_Y[0]`.

## References

* [Stacks Project, Tag 0D6H](https://stacks.math.columbia.edu/tag/0D6H)
* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
* [Stacks Project, Tag 0FPI](https://stacks.math.columbia.edu/tag/0FPI)
* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.RingedToposHom
open DCAG.Cohomology.DerivedPushforward
open DCAG.Cohomology.DerivedPullbackOfToposHom

noncomputable section

namespace DCAG.Cohomology.LerayOfToposHom

universe v v' u u' w w'

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance]
  DCAG.Cohomology.DerivedPullbackOfToposHom.hasLeftDerivedFunctor_pullbackOnHomotopy

/-! ### The structure sheaf in degree zero -/

section Unit

universe v₀ u₀ w₀

variable (Y : RingedTopos.{v₀, u₀, w₀})
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w₀} RingCat.{w₀})]
  [HasSheafify Y.J AddCommGrpCat.{w₀}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w₀}]

omit [Y.J.HasSheafCompose (forget₂ CommRingCat.{w₀} RingCat.{w₀})] in
/-- The terms of the complex `𝒪_Y[0]` are flat. -/
theorem isFlat_single_unit_X (i : ℤ) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v₀, u₀, w₀, w₀} (O := Y.O)
      (((CochainComplex.singleFunctor
          (SheafOfModules.{w₀} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) 0).obj
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).X i) := by
  by_cases h : i = 0
  · subst h
    exact DCAG.SheafOfModules.FlatRetract.isFlat_of_iso Y.O
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ)
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).symm
      (DCAG.SheafOfModules.isFlat_unit Y.O)
  · exact DCAG.SheafOfModules.isFlat_of_isZero Y.O
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ i h)

omit [Y.J.HasSheafCompose (forget₂ CommRingCat.{w₀} RingCat.{w₀})] in
/-- The complex `𝒪_Y[0]` is K-flat with flat terms. -/
theorem isKFlat_single_unit :
    DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat (Y := Y)
      ((HomotopyCategory.quotient
          (SheafOfModules.{w₀} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
        (ComplexShape.up ℤ)).obj
        ((CochainComplex.singleFunctor
            (SheafOfModules.{w₀} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) 0).obj
          (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))) :=
  ⟨DCAG.SheafOfModules.isKFlat_single_unit Y.O, isFlat_single_unit_X Y⟩

end Unit

/-! ### Morphisms and isomorphisms of the target -/

section Localization

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {P X X' : C}

/-- If `F` is bijective on the morphisms from `P` to `X`, then also on those to an isomorphic
object. -/
private theorem bijective_map_of_iso (e : X ≅ X')
    (h : Function.Bijective (F.map : (P ⟶ X) → _)) : Function.Bijective (F.map : (P ⟶ X') → _) := by
  have h' : (F.map : (P ⟶ X') → _) ∘ e.homToEquiv = (F.mapIso e).homToEquiv ∘ F.map :=
    funext fun a ↦ F.map_comp a e.hom
  exact (e.homToEquiv.bijective_comp _).1 (h' ▸ (F.mapIso e).homToEquiv.bijective.comp h)

/-- If `F` is bijective on the morphisms from `P` to `X` and to `X'`, then composition with a
morphism `a : X ⟶ X'` that `F` inverts is bijective. -/
private theorem bijective_comp_of_isIso_map (a : X ⟶ X') [IsIso (F.map a)]
    (h : Function.Bijective (F.map : (P ⟶ X) → _))
    (h' : Function.Bijective (F.map : (P ⟶ X') → _)) :
    Function.Bijective (fun b : P ⟶ X ↦ b ≫ a) := by
  have hc : (F.map : (P ⟶ X') → _) ∘ (fun b : P ⟶ X ↦ b ≫ a) =
      (asIso (F.map a)).homToEquiv ∘ F.map := funext fun b ↦ F.map_comp b a
  exact (Function.Bijective.of_comp_iff' h' _).1
    (hc ▸ (asIso (F.map a)).homToEquiv.bijective.comp h)

end Localization

section Leray

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  [HasSheafify X.J (Type w)] [HasSheafify Y.J (Type w')]
  [IsGrothendieckAbelian.{w}
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))]
  [IsGrothendieckAbelian.{w'}
      (SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))]
  (f : RingedToposHom X Y)

omit [IsGrothendieckAbelian.{w'}
    (SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))] in
/-- For `g : P ⟶ f_* K`, the adjunction `Lf^* ⊣ Rf_*` maps `P ⟶ f_* K ⟶ Rf_* K` to the composite
`Lf^* P ⟶ f^* P ⟶ K`, where the second morphism is adjoint to `g`. -/
theorem derivedAdjunction_homEquiv_symm_qh_map
    (P : HomotopyCategory
        (SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
      (ComplexShape.up ℤ))
    (K : HomotopyCategory
        (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
      (ComplexShape.up ℤ))
    (g : P ⟶ (pushforwardMapHomotopy f).obj K) :
    ((derivedAdjunction f).homEquiv (DerivedCategory.Qh.obj P)
        (DerivedCategory.Qh.obj K)).symm
        (DerivedCategory.Qh.map g ≫ (derivedPushforwardUnit f).app K) =
      (derivedPullbackComparison f).app P ≫ DerivedCategory.Qh.map
        (((pullbackAdjPushforwardMapHomotopy f).homEquiv P K).symm g) := by
  rw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
    derivedAdjunction_counit_fac f K, Adjunction.homEquiv_counit, Functor.map_comp,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ DerivedCategory.Qh.map
    ((pullbackAdjPushforwardMapHomotopy f).counit.app K))
    ((derivedPullbackComparison f).naturality g)

omit [IsGrothendieckAbelian.{w'}
    (SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))] in
/-- Let `I` be a K-injective complex on `X`, and let `Lf^* ⟶ f^*` be an isomorphism at `P`. The
morphisms `P ⟶ f_* I` in the homotopy category are those in the derived category. -/
theorem bijective_qh_map_pushforward_of_isKInjective
    (P : HomotopyCategory
        (SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
      (ComplexShape.up ℤ))
    [IsIso ((derivedPullbackComparison f).app P)]
    (I : CochainComplex
        (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (hI : I.IsKInjective) :
    Function.Bijective (DerivedCategory.Qh.map :
      (P ⟶ (pushforwardMapHomotopy f).obj
        ((HomotopyCategory.quotient
            (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
          (ComplexShape.up ℤ)).obj I)) → _) := by
  let K := (HomotopyCategory.quotient
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (ComplexShape.up ℤ)).obj I
  have : IsIso ((derivedPushforwardUnit f).app K) :=
    DCAG.Cohomology.UnboundedComplexes.isIso_app_of_isKInjective _ _ _ _ I hI
  let e := (asIso ((derivedPushforwardUnit f).app K)).homToEquiv.trans
    ((derivedAdjunction f).homEquiv (DerivedCategory.Qh.obj P) (DerivedCategory.Qh.obj K)).symm
  let e' := ((pullbackAdjPushforwardMapHomotopy f).homEquiv P K).symm.trans
    ((Equiv.ofBijective _
      (CochainComplex.IsKInjective.Qh_map_bijective ((pullbackMapHomotopy f).obj P) I)).trans
        (asIso ((derivedPullbackComparison f).app P)).symm.homFromEquiv)
  have h : e ∘ DerivedCategory.Qh.map = e' :=
    funext fun g ↦ derivedAdjunction_homEquiv_symm_qh_map f P K g
  exact (e.comp_bijective _).1 (h ▸ e'.bijective)

omit [IsGrothendieckAbelian.{w'}
    (SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))] in
/-- Let `I` be a K-injective complex on `X`, let `s : f_* I ⟶ J` be a K-injective resolution, and
let `Lf^* ⟶ f^*` be an isomorphism at `P`. Composition with `s⟦n⟧` is a bijection from the
morphisms `P ⟶ (f_* I)⟦n⟧` in the homotopy category to the morphisms `P ⟶ J⟦n⟧`. -/
theorem bijective_postcomp_quotient_shift_of_isKInjective
    (P : HomotopyCategory
        (SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
      (ComplexShape.up ℤ))
    [IsIso ((derivedPullbackComparison f).app P)]
    (I : CochainComplex
        (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (hI : I.IsKInjective)
    {J : CochainComplex
        (SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) ℤ}
    (s : ((pushforwardModules f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I ⟶ J)
    (hJ : J.IsKInjective) (hs : QuasiIso s) (n : ℤ) :
    Function.Bijective
      (fun a : P ⟶ (HomotopyCategory.quotient
          (SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
            (ComplexShape.up ℤ)).obj
          ((((pushforwardModules f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)⟦n⟧) =>
        a ≫ (HomotopyCategory.quotient
            (SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
          (ComplexShape.up ℤ)).map (s⟦n⟧')) := by
  let Q := HomotopyCategory.quotient
    (SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) (ComplexShape.up ℤ)
  exact bijective_comp_of_isIso_map DerivedCategory.Qh (Q.map (s⟦n⟧'))
    (bijective_map_of_iso DerivedCategory.Qh
      (Q.mapIso ((((pushforwardModules f).mapHomologicalComplex
        (ComplexShape.up ℤ)).commShiftIso n).app I))
      (bijective_qh_map_pushforward_of_isKInjective f P (I⟦n⟧) inferInstance))
    (CochainComplex.IsKInjective.Qh_map_bijective P (J⟦n⟧))

omit [IsGrothendieckAbelian.{w}
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))]
  [IsGrothendieckAbelian.{w'}
    (SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))] in
/-- The comparison `Lf^* ⟶ f^*` is an isomorphism at `𝒪_Y[0]`. -/
theorem isIso_derivedPullbackComparison_app_single_unit :
    IsIso ((derivedPullbackComparison f).app
      ((HomotopyCategory.quotient
          (SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
        (ComplexShape.up ℤ)).obj
        ((CochainComplex.singleFunctor
            (SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) 0).obj
          (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))))) :=
  DCAG.Cohomology.DerivedPullbackCompositionOfToposHom.isIso_derivedPullbackComparison_app_isKFlat
    f _ (isKFlat_single_unit Y)

end Leray

end DCAG.Cohomology.LerayOfToposHom

end

end
