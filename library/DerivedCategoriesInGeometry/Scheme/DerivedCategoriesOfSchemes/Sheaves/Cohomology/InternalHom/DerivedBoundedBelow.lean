/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedBoundedBelow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtLocalToGlobal
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedCategorySections
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.LeftTExactness
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DerivedCategories.Resolution.InjectiveResolution

/-!
# Bounds for the derived internal Hom

Let `K` and `L` be complexes on a ringed space.  If `K` has no cohomology above degree `d` and `L`
has none below `b`, then `R𝓗om(K, L)` has none below `b - d`.

## Main results

* `DCAG.SheafOfModules.isGE_derivedSheafHom`: this statement.
* `DCAG.SheafOfModules.isBoundedBelow_derivedSheafHom`: `R𝓗om(K, L)` is bounded below for `K`
  bounded above and `L` bounded below.

## References

* [Stacks Project, Tag 0D0C](https://stacks.math.columbia.edu/tag/0D0C)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
  DerivedCategory

namespace DCAG.SheafOfModules

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)

/-- A complex without cohomology below degree `b` is represented by a K-injective complex that is
zero below degree `b`. -/
private theorem exists_isStrictlyGE_isKInjective_model
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (L : DerivedCategory (StructureSheafModules Rc)) (b : ℤ) (hL : L.IsGE b) :
    ∃ J : CochainComplex (StructureSheafModules Rc) ℤ,
      J.IsStrictlyGE b ∧ J.IsKInjective ∧ Nonempty (DerivedCategory.Q.obj J ≅ L) := by
  have := hL
  obtain ⟨C, hC, ⟨iC⟩⟩ := L.exists_iso_Q_obj_of_isGE b
  have := hC
  obtain ⟨J, -, hJ⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE b C
  have := hJ
  exact ⟨J.cocomplex, hJ, CochainComplex.isKInjective_of_injective J.cocomplex b,
    ⟨(asIso (DerivedCategory.Q.map J.ι)).symm ≪≫ iC.symm⟩⟩

variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Let `P` be zero above degree `d`, and let `J` be K-injective and zero below degree `b`.  Then
the complex `𝓗om(P, J)` has no cohomology below degree `b - d`. -/
private theorem isGE_sheafHomComplex_of_isStrictlyLE_of_isStrictlyGE
    (P J : CochainComplex (StructureSheafModules Rc) ℤ) (d b : ℤ)
    [P.IsStrictlyLE d] [J.IsStrictlyGE b] [J.IsKInjective] :
    (sheafHomComplex Rc P J).obj.IsGE (b - d) := by
  refine isGE_sheafHomComplex_of_locally_subsingleton Rc P J (b - d) (fun _ ↦ True)
    (fun _ U hU ↦ ⟨U, hU, le_rfl, trivial⟩) fun U _ n hn ↦ ?_
  have hP : (restrictComplex Rc P U).IsStrictlyLE d :=
    (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi ↦
      Functor.map_isZero (_root_.SheafOfModules.overFunctor (structureSheaf Rc) U)
        (P.isZero_of_isStrictlyLE d i hi)
  have hJ : (restrictComplex Rc J U).IsStrictlyGE b :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi ↦
      Functor.map_isZero (_root_.SheafOfModules.overFunctor (structureSheaf Rc) U)
        (J.isZero_of_isStrictlyGE b i hi)
  have hA : (DerivedCategory.Q.obj (restrictComplex Rc P U)).IsLE d := inferInstance
  have hB : (DerivedCategory.Q.obj (restrictComplex Rc J U)).IsGE b := inferInstance
  have hBn : ((DerivedCategory.Q.obj (restrictComplex Rc J U))⟦n⟧).IsGE (b - n) :=
    DerivedCategory.TStructure.t.isGE_shift _ b n (b - n) (by lia)
  exact ⟨fun f g ↦ (DerivedCategory.TStructure.t.zero f d (b - n) (by lia)).trans
    (DerivedCategory.TStructure.t.zero g d (b - n) (by lia)).symm⟩

/-- If `K` has no cohomology above degree `d` and `L` has none below `b`, then `R𝓗om(K, L)` has
none below `b - d`. -/
public theorem isGE_derivedSheafHom
    (K L : DerivedCategory (StructureSheafModules Rc)) (d b : ℤ)
    (hK : K.IsLE d) (hL : L.IsGE b) :
    (((derivedSheafHom Rc).obj (op K)).obj L).IsGE (b - d) := by
  have := hK
  obtain ⟨P, hP, ⟨eP⟩⟩ := K.exists_iso_Q_obj_of_isLE d
  obtain ⟨J, hJ, hJinj, ⟨eJ⟩⟩ := exists_isStrictlyGE_isKInjective_model Rc L b hL
  have := hP
  have := hJ
  have := hJinj
  have hmodel : (DerivedCategory.Q.obj (sheafHomComplex Rc P J).obj).IsGE (b - d) := by
    have := isGE_sheafHomComplex_of_isStrictlyLE_of_isStrictlyGE Rc P J d b
    infer_instance
  refine DerivedCategory.TStructure.t.isGE_of_iso (X := DerivedCategory.Q.obj
    (sheafHomComplex Rc P J).obj) ?_ (b - d)
  exact (derivedSheafHomComparison Rc P J).symm ≪≫
    ((derivedSheafHom Rc).mapIso eP.op).app (DerivedCategory.Q.obj J) ≪≫
      ((derivedSheafHom Rc).obj (op K)).mapIso eJ

/-- If `K` is bounded above and `L` is bounded below, then `R𝓗om(K, L)` is bounded below.  This is
one assertion of [Stacks, Tag 0D0C], for any ringed space. -/
@[stacks 0D0C "the bound"]
public theorem isBoundedBelow_derivedSheafHom
    (K L : DerivedCategory (StructureSheafModules Rc))
    (hK : DerivedCategoryB.IsBoundedAbove K) (hL : DerivedCategoryB.IsBoundedBelow L) :
    DerivedCategoryB.IsBoundedBelow (((derivedSheafHom Rc).obj (op K)).obj L) := by
  obtain ⟨d, hd⟩ := hK
  obtain ⟨b, hb⟩ := hL
  have hK' : K.IsLE (d + 1) := (DerivedCategory.isLE_iff K (d + 1)).mpr fun i hi ↦
    hd i (by lia)
  have hL' : L.IsGE b := (DerivedCategory.isGE_iff L b).mpr hb
  exact ⟨b - (d + 1), fun i hi ↦
    (DerivedCategory.isGE_iff _ (b - (d + 1))).1
      (isGE_derivedSheafHom Rc K L (d + 1) b hK' hL') i hi⟩

end DCAG.SheafOfModules

end
