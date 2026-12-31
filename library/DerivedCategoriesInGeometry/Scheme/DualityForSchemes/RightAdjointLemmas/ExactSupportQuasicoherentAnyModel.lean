/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/ExactSupportQuasicoherentAnyModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportQuasicoherent
public import Preliminaries.DerivedCategories.InternalHomComplex

/-!
# Derived sheaf Hom with exact support for every choice of the derived categories

Let `i : Z ⟶ W` be a pseudo-coherent closed immersion of schemes. The statement that `Rℋom(𝒪_Z, -)`
maps `D⁺_QCoh(𝒪_W)` to `D⁺_QCoh(𝒪_Z)` is one on complexes: if `K ⟶ J` is a K-injective resolution of
a complex with quasi-coherent cohomology that is bounded below, then so is the cohomology of
`ℋom(𝒪_Z, J)`. So it holds for every choice of the derived categories, in particular for the locally
small ones.

## Main definitions

* `DCAG.Duality.AnyModel.derivedSheafHomExactSupport`: the functor `Rℋom(𝒪_Z, -)` for given derived
  categories.
* `DCAG.Duality.AnyModel.derivedSheafHomExactSupportObjIso`: its value in terms of a K-injective
  resolution.

## Main results

* `DCAG.Duality.exists_isZero_isQuasicoherent_homology_sheafHomExactSupport`: the statement on
  complexes.
* `DCAG.Duality.AnyModel.isBoundedBelow_isQuasicoherent_derivedSheafHomExactSupport_obj`: the
  statement for given derived categories.

## References

* [Stacks Project, Tag 0A78](https://stacks.math.columbia.edu/tag/0A78)
* [Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingedSpaceModuleAdjunction

universe w u

namespace DCAG.Duality.AnyModel

/-! ### `Rℋom(𝒪_Z, -)` for given derived categories -/

section

variable (S : ClosedQuotientMorphismOfRingedSpaces.{u})
  [HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheafRing S.X))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheafRing S.Z))]

/-- The functor `ℋom(𝒪_Z, -)` has a pointwise right derived functor on unbounded complexes. -/
instance hasPointwiseRightDerivedFunctor_sheafHomExactSupport :
    (S.sheafHomExactSupport.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasPointwiseRightDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing S.X))
          (ComplexShape.up ℤ)) :=
  DCAG.DerivedFunctor.hasPointwiseRightDerivedFunctor_of_exists_isKInjective _
    (fun K ↦ DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _ K)

/-- The functor `Rℋom(𝒪_Z, -) : D(𝒪_X) ⥤ D(𝒪_Z)` for given derived categories. -/
abbrev derivedSheafHomExactSupport :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing S.X)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing S.Z)) :=
  (S.sheafHomExactSupport.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing S.X)) (ComplexShape.up ℤ))

/-- The natural transformation from `ℋom(𝒪_Z, -)` to its right derived functor. -/
abbrev derivedSheafHomExactSupportComparison :
    S.sheafHomExactSupport.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ derivedSheafHomExactSupport.{w} S :=
  (S.sheafHomExactSupport.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing S.X)) (ComplexShape.up ℤ))

/-- The natural transformation from `ℋom(𝒪_Z, -)` to its right derived functor is an isomorphism at
a K-injective complex. -/
theorem isIso_derivedSheafHomExactSupportComparison_app_of_isKInjective
    (J : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ) [J.IsKInjective] :
    IsIso ((derivedSheafHomExactSupportComparison.{w} S).app
      ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing S.X))
        (ComplexShape.up ℤ)).obj J)) :=
  DCAG.DerivedFunctor.isIso_totalRightDerivedUnit_app_of_isKInjective S.sheafHomExactSupport J

/-- For a K-injective resolution `s : K ⟶ J`, `Rℋom(𝒪_Z, K)` is the class of `ℋom(𝒪_Z, J)`. -/
def derivedSheafHomExactSupportObjIso
    {K J : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ} (s : K ⟶ J)
    (hJ : J.IsKInjective) (hs : QuasiIso s) :
    (derivedSheafHomExactSupport.{w} S).obj (DerivedCategory.Qh.obj
        ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing S.X))
          (ComplexShape.up ℤ)).obj K)) ≅
      DerivedCategory.Q.obj ((S.sheafHomExactSupport.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj J) :=
  have := (DCAG.SmallDerivedCategory.isIso_Qh_map_quotient_map_iff s).2 hs
  have := isIso_derivedSheafHomExactSupportComparison_app_of_isKInjective.{w} S J
  (derivedSheafHomExactSupport.{w} S).mapIso (asIso (DerivedCategory.Qh.map
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map s))) ≪≫
    (asIso ((derivedSheafHomExactSupportComparison.{w} S).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj J))).symm ≪≫
    (DCAG.SmallDerivedCategory.mapHomotopyCategoryCompQhFactors S.sheafHomExactSupport).app J

end

/-- The cohomology objects of the class of a complex are those of the complex. -/
def homologyQhObjIso {A : Type (u + 1)} [Category.{u} A] [Abelian A] [HasDerivedCategory.{w} A]
    (K : CochainComplex A ℤ) (n : ℤ) :
    (DerivedCategory.homologyFunctor A n).obj (DerivedCategory.Qh.obj
        ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K)) ≅
      K.homology n :=
  (DerivedCategory.homologyFunctor A n).mapIso
      ((DerivedCategory.quotientCompQhIso A).app K) ≪≫
    (DerivedCategory.homologyFunctorFactors A n).app K

end DCAG.Duality.AnyModel

namespace DCAG.Duality

/-! ### The result for complexes -/

section Standard

/-- Let `X n ≅ Y n` for all `n`. If `X n` is zero for small `n` and has the property `P` for all
`n`, then so does `Y n`. -/
private theorem isBoundedBelow_and_prop_of_iso {A : Type*} [Category A] [HasZeroMorphisms A]
    (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms] {X Y : ℤ → A} (e : ∀ n, X n ≅ Y n)
    (h : (∃ b : ℤ, ∀ n : ℤ, n < b → IsZero (X n)) ∧ ∀ n, P (X n)) :
    (∃ b : ℤ, ∀ n : ℤ, n < b → IsZero (Y n)) ∧ ∀ n, P (Y n) :=
  ⟨h.1.imp fun _ hb n hn ↦ (hb n hn).of_iso (e n).symm, fun n ↦ P.prop_of_iso (e n) (h.2 n)⟩

attribute [local instance 10000] HasDerivedCategory.standard

/-- Let `i : Z ⟶ W` be a pseudo-coherent closed immersion, `K` a complex of `𝒪_W`-modules with
quasi-coherent cohomology that is zero below `b`, and `s : K ⟶ J` a K-injective resolution. Then the
cohomology of `ℋom(𝒪_Z, J)` is quasi-coherent and bounded below. -/
theorem exists_isZero_isQuasicoherent_homology_sheafHomExactSupport
    {Z W : Scheme.{u}} (i : Z ⟶ W) [IsClosedImmersion i] (hi : PseudoCoherent i)
    {K J : CochainComplex (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) ℤ}
    (hqc : ∀ n : ℤ, (K.homology n).IsQuasicoherent)
    (b : ℤ) (hb : ∀ n : ℤ, n < b → IsZero (K.homology n))
    (s : K ⟶ J) (hJ : J.IsKInjective) (hs : QuasiIso s) :
    (∃ b' : ℤ, ∀ n : ℤ, n < b' →
        IsZero (((Functor.mapHomologicalComplex
          (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).sheafHomExactSupport
          (ComplexShape.up ℤ)).obj J).homology n)) ∧
      ∀ n : ℤ, (((Functor.mapHomologicalComplex
        (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).sheafHomExactSupport
        (ComplexShape.up ℤ)).obj J).homology n).IsQuasicoherent := by
  set S := DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i with hS
  set E := DerivedCategory.Qh.obj ((HomotopyCategory.quotient
    (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) (ComplexShape.up ℤ)).obj K) with hE
  obtain ⟨hbdd, hcoh⟩ := isBoundedBelow_and_prop_of_iso
    (SheafOfModules.isQuasicoherent W.ringCatSheaf) (fun n ↦ (AnyModel.homologyQhObjIso K n).symm)
    ⟨⟨b, hb⟩, hqc⟩
  have hQC := AlgebraicGeometry.Scheme.derivedSheafHomExactSupport_mem_derivedCategoryBPlus
    i hi E ⟨hbdd, hcoh⟩
  have eZ : ∀ n : ℤ, (DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)) n).obj
          (S.derivedSheafHomExactSupport.obj E) ≅
      ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homology n :=
    fun n ↦ (DerivedCategory.homologyFunctor _ n).mapIso
        (AnyModel.derivedSheafHomExactSupportObjIso S s hJ hs) ≪≫
      (DerivedCategory.homologyFunctorFactors _ n).app _
  exact isBoundedBelow_and_prop_of_iso (SheafOfModules.isQuasicoherent Z.ringCatSheaf) eZ hQC

end Standard

/-! ### Any choice of the derived categories -/

namespace AnyModel

/-- Let `i : Z ⟶ W` be a pseudo-coherent closed immersion. If the cohomology of `E` in `D(𝒪_W)` is
quasi-coherent and bounded below, then so is that of `Rℋom(𝒪_Z, E)` ([Stacks, Tag 0A78, (1)]). -/
theorem isBoundedBelow_isQuasicoherent_derivedSheafHomExactSupport_obj
    {Z W : Scheme.{u}} (i : Z ⟶ W) [IsClosedImmersion i] (hi : PseudoCoherent i)
    [HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheafRing
        (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).X))]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheafRing
        (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).Z))]
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing
        (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).X)))
    (hcoh : ∀ n : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing
        (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).X)) n).obj E).IsQuasicoherent)
    (b : ℤ) (hb : ∀ n : ℤ, n < b → IsZero ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing
        (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).X)) n).obj E)) :
    (∃ b' : ℤ, ∀ n : ℤ, n < b' → IsZero ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (structureSheafRing
        (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).Z)) n).obj
          ((derivedSheafHomExactSupport.{w}
            (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i)).obj E))) ∧
      ∀ n : ℤ, ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (structureSheafRing
        (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).Z)) n).obj
          ((derivedSheafHomExactSupport.{w}
            (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i)).obj
              E)).IsQuasicoherent := by
  let S := DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i
  let K := DerivedCategory.Q.objPreimage E
  let eE : DerivedCategory.Qh.obj ((HomotopyCategory.quotient
      (SheafOfModules.{u} (structureSheafRing S.X)) (ComplexShape.up ℤ)).obj K) ≅ E :=
    (DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (structureSheafRing S.X))).app K ≪≫
      DerivedCategory.Q.objObjPreimageIso E
  obtain ⟨⟨b, hKb⟩, hKcoh⟩ := isBoundedBelow_and_prop_of_iso
    (SheafOfModules.isQuasicoherent W.ringCatSheaf)
    (fun n ↦ ((DerivedCategory.homologyFunctor _ n).mapIso eE).symm ≪≫ homologyQhObjIso K n)
    ⟨⟨b, hb⟩, hcoh⟩
  obtain ⟨J, s, hJ, hs⟩ := DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian
    (SheafOfModules.{u} (structureSheafRing S.X)) K
  obtain ⟨⟨b', hb'⟩, hqc'⟩ :=
    exists_isZero_isQuasicoherent_homology_sheafHomExactSupport i hi hKcoh b hKb s hJ hs
  have eZ : ∀ n : ℤ, (DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (structureSheafRing S.Z)) n).obj
          ((derivedSheafHomExactSupport.{w} S).obj E) ≅
      ((Functor.mapHomologicalComplex S.sheafHomExactSupport
        (ComplexShape.up ℤ)).obj J).homology n := fun n ↦
    (DerivedCategory.homologyFunctor _ n).mapIso
        ((derivedSheafHomExactSupport.{w} S).mapIso eE).symm ≪≫
      (DerivedCategory.homologyFunctor _ n).mapIso
        (derivedSheafHomExactSupportObjIso.{w} S s hJ hs) ≪≫
      (DerivedCategory.homologyFunctorFactors _ n).app _
  exact isBoundedBelow_and_prop_of_iso (SheafOfModules.isQuasicoherent Z.ringCatSheaf)
    (fun n ↦ (eZ n).symm) ⟨⟨b', hb'⟩, hqc'⟩

end AnyModel

end DCAG.Duality

end
