/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedExtensionScalars.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
public import Preliminaries.DerivedCategories.LeftDerivedCommShift
public import Preliminaries.MoreOnAlgebra.ExtendScalars.KFlat
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.Tags.StacksAttribute

/-!
# Derived extension of scalars

Let `f : R →+* A` be a homomorphism of commutative rings.  Extension of scalars has an exact left
derived functor `- ⊗ᴸ_R A` from `D(R)` to `D(A)`, which K-flat complexes compute.  The universes of
the two rings and of the modules are independent, and the models of the derived categories are
arguments.

## Main definitions

* `CochainComplex.DerivedExtensionScalars.TotalDerivedExtensionScalars`: an exact left derived
  functor of extension of scalars, with its comparison.
* `CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars`: a choice of one.

## Main results

* `CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars_exists`: one exists.
* `CochainComplex.DerivedExtensionScalars.TotalDerivedExtensionScalars.comparison_isIso_of_kFlat`:
  the comparison is invertible on K-flat complexes.
* `CochainComplex.DerivedExtensionScalars.TotalDerivedExtensionScalars.maps_t_le`: derived extension
  of scalars preserves the complexes with cohomology in degrees at most `n`.

## References

* [Stacks Project, Tag 06Y5](https://stacks.math.columbia.edu/tag/06Y5)
* [Stacks Project, Tag 06Y6](https://stacks.math.columbia.edu/tag/06Y6)
-/

@[expose] public noncomputable section

open CategoryTheory

universe uR uA u v w wR wA

namespace CochainComplex.DerivedExtensionScalars

section Complex

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)

/-- Extension of scalars on complexes, with values in the derived category. -/
def extensionOfScalarsComplex [HasDerivedCategory.{wA} (ModuleCat.{max uA (max uR v)} A)] :
    CochainComplex (ModuleCat.{max uA (max uR v)} R) ℤ ⥤
      DerivedCategory (ModuleCat.{max uA (max uR v)} A) :=
  (ModuleCat.extendScalars.{uR, uA, max uA (max uR v)} f).mapHomologicalComplex
    (ComplexShape.up ℤ) ⋙ DerivedCategory.Q

instance instCommShiftExtensionOfScalarsComplex
    [HasDerivedCategory.{wA} (ModuleCat.{max uA (max uR v)} A)] :
    (extensionOfScalarsComplex.{uR, uA, v, wA} f).CommShift ℤ :=
  inferInstanceAs (((ModuleCat.extendScalars.{uR, uA, max uA (max uR v)} f).mapHomologicalComplex
    (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).CommShift ℤ)

end Complex

variable {R : Type u} {A : Type w} [CommRing R] [CommRing A] (f : R →+* A)

/-- `extensionOfScalarsComplex` with the universes in another order. -/
def extensionOfScalarsComplexGeneral [HasDerivedCategory.{wA} (ModuleCat.{max v u w} A)] :
    CochainComplex (ModuleCat.{max v u w} R) ℤ ⥤ DerivedCategory (ModuleCat.{max v u w} A) :=
  extensionOfScalarsComplex.{u, w, v, wA} f

instance instCommShiftExtensionOfScalarsComplexGeneral
    [HasDerivedCategory.{wA} (ModuleCat.{max v u w} A)] :
    (extensionOfScalarsComplexGeneral.{u, v, w, wA} f).CommShift ℤ :=
  instCommShiftExtensionOfScalarsComplex.{u, w, v, wA} f

/-- The commutation with shifts is that of extension of scalars, then that of `Q`. -/
lemma extensionOfScalarsComplexGeneral_commShiftIso_hom_app
    [HasDerivedCategory.{wA} (ModuleCat.{max v u w} A)]
    [(ModuleCat.extendScalars.{u, w, max v u w} f).Additive]
    (n : ℤ) (X : CochainComplex (ModuleCat.{max v u w} R) ℤ) :
    ((extensionOfScalarsComplexGeneral.{u, v, w, wA} f).commShiftIso n).hom.app X =
      DerivedCategory.Q.map
        (((ModuleCat.extendScalars.{u, w, max v u w} f).mapCochainComplexShiftIso n).hom.app X) ≫
      (DerivedCategory.Q.commShiftIso n).hom.app
        (((ModuleCat.extendScalars.{u, w, max v u w} f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj X) :=
  Functor.CommShift.comp_commShiftIso_hom_app
    ((ModuleCat.extendScalars.{u, w, max v u w} f).mapHomologicalComplex (ComplexShape.up ℤ))
    DerivedCategory.Q n X

variable [HasDerivedCategory.{wR} (ModuleCat.{max v u w} R)]
  [HasDerivedCategory.{wA} (ModuleCat.{max v u w} A)]

/-- A left derived functor `- ⊗ᴸ_R A` of extension of scalars along `f : R →+* A`, exact and with
its comparison. -/
@[stacks 06Y5 "the functor for N = A"]
structure TotalDerivedExtensionScalars where
  /-- The functor `- ⊗ᴸ_R A`. -/
  functor : DerivedCategory (ModuleCat.{max v u w} R) ⥤
    DerivedCategory (ModuleCat.{max v u w} A)
  /-- The functor commutes with shifts. -/
  commShift : functor.CommShift ℤ
  /-- The functor is exact. -/
  isTriangulated : letI := commShift; functor.IsTriangulated
  /-- The comparison with extension of scalars on complexes. -/
  comparison : DerivedCategory.Q ⋙ functor ⟶ extensionOfScalarsComplexGeneral.{u, v, w, wA} f
  /-- The comparison is compatible with shifts. -/
  comparison_commShift : letI := commShift; NatTrans.CommShift comparison ℤ
  /-- The functor is the left derived functor of extension of scalars. -/
  isLeftDerived : functor.IsLeftDerivedFunctor comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max v u w} R) (ComplexShape.up ℤ))

namespace TotalDerivedExtensionScalars

attribute [instance] commShift isTriangulated isLeftDerived comparison_commShift

variable {f} (D : TotalDerivedExtensionScalars.{u, v, w, wR, wA} f)

instance additive : D.functor.Additive := inferInstance

/-- The comparison is invertible on K-flat complexes. -/
lemma comparison_isIso_of_kFlat (P : CochainComplex (ModuleCat.{max v u w} R) ℤ)
    (hP : CochainComplex.KFlat.{u, max v w} P) : IsIso (D.comparison.app P) :=
  have : D.functor.IsLeftDerivedFunctor (F := extendScalarsLarge f ⋙ DerivedCategory.Q) D.comparison
    (HomologicalComplex.quasiIso _ _) := D.isLeftDerived
  DerivedTensor.KFlatDerived.isIso_extensionCounit_app_of_kFlat.{u, w, v, wR, wA} f D.functor
    D.comparison P hP

/-- The comparison is invertible on bounded above complexes of projective modules. -/
lemma comparison_isIso_of_projective (P : CochainComplex (ModuleCat.{max v u w} R) ℤ) (n : ℤ)
    [P.IsStrictlyLE n] [∀ i, Projective (P.X i)] : IsIso (D.comparison.app P) :=
  have : ∀ i, Module.Flat R (P.X i) := fun _ ↦ inferInstance
  D.comparison_isIso_of_kFlat P (CochainComplex.KFlat.kFlat_of_flat.{u, max v w} P n)

/-- Derived extension of scalars preserves the complexes with cohomology in degrees at most `n`: a
resolution by projective modules is zero above `n`. -/
lemma maps_t_le (X : DerivedCategory (ModuleCat.{max v u w} R)) (n : ℤ) [X.IsLE n] :
    (D.functor.obj X).IsLE n := by
  let P : ObjectProperty (ModuleCat.{max v u w} R) := fun M ↦ Projective M
  have : P.ContainsZero := ⟨_, Limits.isZero_zero _, (Limits.isZero_zero _).projective⟩
  obtain ⟨K, _, ⟨e⟩⟩ := X.exists_iso_Q_obj_of_isLE n
  obtain ⟨L, π, _, _, hL, _⟩ := (CochainComplex.exists_quasiIso_prop P
    (fun M ↦ ⟨Projective.over M, inferInstance, Projective.π M, inferInstance⟩) n).1 K
  have : ∀ i, Projective (L.X i) := hL
  have := D.comparison_isIso_of_projective L n
  have : ((extensionOfScalarsComplexGeneral.{u, v, w, wA} f).obj L).IsLE n :=
    inferInstanceAs ((DerivedCategory.Q.obj (((ModuleCat.extendScalars.{u, w, max v u w}
      f).mapHomologicalComplex (.up ℤ)).obj L)).IsLE n)
  exact DerivedCategory.TStructure.t.isLE_of_iso
    ((D.functor.mapIso (e ≪≫ (asIso (DerivedCategory.Q.map π)).symm)) ≪≫
      asIso (D.comparison.app L)).symm n

end TotalDerivedExtensionScalars

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
  [HasDerivedCategory.{wR} (ModuleCat.{max v uR uA} R)]
  [HasDerivedCategory.{wA} (ModuleCat.{max v uR uA} A)]

open DerivedTensor.KFlatDerived in
/-- Extension of scalars has an exact left derived functor. -/
@[sga "5 X 3.4" "special case"]
theorem totalDerivedExtensionScalars_exists :
    Nonempty (TotalDerivedExtensionScalars.{uR, v, uA, wR, wA} f) := by
  obtain ⟨F, α, _, hα⟩ := exists_isLeftDerivedFunctor_homotopy.{max v uA, uR}
    (isIso_extensionHomotopy_map f)
  let := Functor.IsLeftDerivedFunctor.commShift F α (HomotopyCategory.quasiIso _ (.up ℤ)) ℤ
  have := Functor.IsLeftDerivedFunctor.commShift_comparison F α
    (HomotopyCategory.quasiIso _ (.up ℤ)) ℤ
  let : (extendScalarsLarge f).CommShift ℤ := inferInstanceAs
    (((ModuleCat.extendScalars.{uR, uA, max v uR uA} f).mapHomologicalComplex (.up ℤ)).CommShift ℤ)
  let e : HomotopyCategory.quotient _ _ ⋙ extensionHomotopy f ≅
    extensionOfScalarsComplexGeneral.{uR, v, uA, wA} f := extensionHomotopyFactors f
  have hβ := isIso_comparisonOfHomotopy_app.{max v uA, uR} _ _ e α hα
  have : NatTrans.CommShift e.hom ℤ := by
    simp only [e, extensionHomotopyFactors, Iso.trans_hom, Iso.symm_hom,
      Functor.isoWhiskerRight_hom]
    exact inferInstanceAs (NatTrans.CommShift (_ ≫ Functor.whiskerRight _ _ ≫ _ ≫
      Functor.whiskerLeft ((ModuleCat.extendScalars.{uR, uA, max v uR uA} f).mapHomologicalComplex
        (.up ℤ)) _) ℤ)
  exact ⟨{ functor := F
           commShift := inferInstance
           isTriangulated := isTriangulated_of_isIso_on_kFlat.{max v uA, uR} α hα
           comparison := comparisonOfHomotopy.{max v uA, uR} e α
           comparison_commShift := by
             dsimp only [comparisonOfHomotopy]
             infer_instance
           isLeftDerived := DerivedTensor.KFlatDerived.isLeftDerivedFunctor_of_isIso_on_kFlat.{max v
             uA, uR} _ _ e F _ hβ }⟩

/-- A derived extension of scalars along `f`. -/
def totalDerivedExtensionScalars : TotalDerivedExtensionScalars.{uR, v, uA, wR, wA} f :=
  Classical.choice (totalDerivedExtensionScalars_exists f)

/-- `totalDerivedExtensionScalars` with the universes in another order. -/
def derivedExtensionScalarsGeneral {R : Type u} {A : Type w} [CommRing R] [CommRing A]
    (f : R →+* A) [HasDerivedCategory.{wR} (ModuleCat.{max v u w} R)]
    [HasDerivedCategory.{wA} (ModuleCat.{max v u w} A)] :
    TotalDerivedExtensionScalars.{u, v, w, wR, wA} f :=
  totalDerivedExtensionScalars.{u, w, v, wR, wA} f

end CochainComplex.DerivedExtensionScalars

end
