/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DerivedHomDuality/HomShift/DerivedShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.HomShift.CochainShift
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.Homothety
public import Preliminaries.MoreOnAlgebra.Dualizing.DualizingDerivedHom

/-!
# Derived Hom and the shift of the target

Let `A` be a commutative ring and `Ω` an object of `D(A)`. Then `RHom_A(K, Ω⟦i⟧) = RHom_A(K, Ω)⟦i⟧`,
naturally in `K`.

## Main definitions

* `DCAG.DerivedHom.HomShift.derivedHomShiftIsoOfModel`: the isomorphism for a K-injective complex.
* `Dualizing.dualizingDerivedHomShiftIso`: the isomorphism for every `Ω`.

## Main results

* `DCAG.DerivedHom.HomShift.derivedHomModelIso_naturality`: for K-injective `J` the isomorphism of
  `RHom_A(L, J)` with the Hom complex is natural in `L`.

## Implementation notes

The derived category is the standard one, as in `Dualizing.dualizingDerivedHomFunctor`. Complexes
are taken over `ULift A`, for which the derived Hom of `derivedHomAdjunctionOverRing` is
constructed.

## References

* [Stacks Project, Tag 0A7C](https://stacks.math.columbia.edu/tag/0A7C)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0FNN](https://stacks.math.columbia.edu/tag/0FNN)
-/

@[expose] public noncomputable section

open CategoryTheory CochainComplex CochainComplex.HomComplex

namespace DCAG.DerivedHom.HomShift

universe u v w

attribute [local instance] HasDerivedCategory.standard

/-- Every object of the derived category of modules is represented by a K-injective complex. -/
theorem exists_isKInjective_model {R : Type u} [CommRing R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (X : DerivedCategory (ModuleCat.{u} R)) :
    ∃ I : CochainComplex (ModuleCat.{u} R) ℤ,
      I.IsKInjective ∧ Nonempty (DerivedCategory.Q.obj I ≅ X) := by
  obtain ⟨I, f, hf, hI⟩ :=
    CochainComplex.exists_quasiIso_isKInjective (DerivedCategory.Q.objPreimage X)
  exact ⟨I, hI, ⟨(asIso (DerivedCategory.Q.map f)).symm ≪≫
    DerivedCategory.Q.objObjPreimageIso X⟩⟩

variable (A : Type u) [CommRing A]

/-- The functor from complexes of `ULift A`-modules to `D(A)`. It is an abbreviation, since its
value on a K-injective complex is the target of `derivedHomModelIso`. -/
abbrev scalarLocalization :
    Model.Complex (ULift.{v} A) ⥤ DerivedCategory (ModuleCat.{max u v} A) :=
  DerivedCategory.Q ⋙ (derivedScalarEquivalence.{u, v} A).functor

/-- Let `J` be K-injective. The isomorphism of `RHom_A(L, J)` with the Hom complex is natural in
`L`. -/
theorem derivedHomModelIso_naturality (L L' J : Model.Complex (ULift.{v} A))
    [J.IsKInjective] (f : L' ⟶ L) :
    (derivedHomAdjunctionOverRing.{u, v, max u v + 1} A).hom.map
        (((derivedScalarEquivalence.{u, v} A).functor.map (DerivedCategory.Q.map f)).op,
          𝟙 ((derivedScalarEquivalence.{u, v} A).functor.obj (DerivedCategory.Q.obj J))) ≫
      (derivedHomModelIso.{u, v} A L' J).hom =
    (derivedHomModelIso.{u, v} A L J).hom ≫
      (derivedScalarEquivalence.{u, v} A).functor.map
        (DerivedCategory.Q.map (DCAG.HomComplex.TensorHomMap.precomp (ULift.{v} A) L' L J f)) := by
  have h1 := (derivedHomULiftIso.{u, v} A).hom.naturality
    (X := (Opposite.op (DerivedCategory.Q.obj L), DerivedCategory.Q.obj J))
    (Y := (Opposite.op (DerivedCategory.Q.obj L'), DerivedCategory.Q.obj J))
    ((DerivedCategory.Q.map f).op, 𝟙 (DerivedCategory.Q.obj J))
  have h2 := (derivedHomAdjunctionULift.{u, v, max u v + 1} (R := A)).homIso_naturality f (𝟙 J)
  simp only [Functor.comp_map, Functor.prod_map, Functor.op_map, Quiver.Hom.unop_op,
    Prod.mkHom, CategoryTheory.Functor.map_id] at h1
  rw [CategoryTheory.Functor.map_id, DCAG.HomComplex.TensorHomMap.postcomp_id, Category.comp_id]
    at h2
  dsimp only [derivedHomModelIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  rw [reassoc_of% h1, ← CategoryTheory.Functor.map_comp, h2,
    CategoryTheory.Functor.map_comp, Category.assoc]

/-- Let `J` be K-injective. The isomorphism of `RHom_A(L, J)` with the Hom complex, as one of
functors of `L`. -/
def derivedHomModelComparison (J : Model.Complex (ULift.{v} A)) [J.IsKInjective] :
    (scalarLocalization.{u, v} A).op ⋙
        Dualizing.dualizingDerivedHomFunctor.{u, v} A ((scalarLocalization.{u, v} A).obj J) ≅
      homComplexInto (ULift.{v} A) J ⋙ scalarLocalization.{u, v} A :=
  NatIso.ofComponents (fun F ↦ derivedHomModelIso.{u, v} A F.unop J) (by
    intro F F' f
    dsimp [homComplexInto, Model.homComplexFunctor]
    simp only [DCAG.HomComplex.TensorHomMap.postcomp_id, Category.comp_id]
    exact derivedHomModelIso_naturality A F.unop F'.unop J f.unop)

/-- The equivalence of `D(ULift A)` with `D(A)` commutes with the shift. -/
@[instance_reducible]
def scalarEquivalenceCommShift : (derivedScalarEquivalence.{u, v} A).functor.CommShift ℤ :=
  inferInstanceAs
    ((uliftModuleEquivalence.{u, max u v, v} A).functor.mapDerivedCategory.CommShift ℤ)

/-- The functor from complexes of `ULift A`-modules to `D(A)` is a localization at the
quasi-isomorphisms. -/
theorem scalarLocalization_isLocalization : (scalarLocalization.{u, v} A).IsLocalization
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} (ULift.{v} A)) (ComplexShape.up ℤ)) :=
  Functor.IsLocalization.of_equivalence_target DerivedCategory.Q _ _
    (derivedScalarEquivalence.{u, v} A) (Iso.refl _)

attribute [local instance] scalarEquivalenceCommShift scalarLocalization_isLocalization

/-- Let `J` be K-injective. Then `RHom_A(K, J⟦a⟧) = RHom_A(K, J)⟦a⟧`, naturally in `K`. -/
def derivedHomShiftIsoOfModel (J : Model.Complex (ULift.{v} A)) [J.IsKInjective] (a : ℤ) :
    Dualizing.dualizingDerivedHomFunctor.{u, v} A ((scalarLocalization.{u, v} A).obj (J⟦a⟧)) ≅
      Dualizing.dualizingDerivedHomFunctor.{u, v} A ((scalarLocalization.{u, v} A).obj J) ⋙
        CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{max u v} A)) a := by
  letI : Localization.Lifting (scalarLocalization.{u, v} A).op
      (HomologicalComplex.quasiIso (ModuleCat.{max u v} (ULift.{v} A)) (ComplexShape.up ℤ)).op
      (homComplexInto (ULift.{v} A) (J⟦a⟧) ⋙ scalarLocalization.{u, v} A)
      (Dualizing.dualizingDerivedHomFunctor.{u, v} A
        ((scalarLocalization.{u, v} A).obj (J⟦a⟧))) :=
    ⟨derivedHomModelComparison A (J⟦a⟧)⟩
  letI : Localization.Lifting (scalarLocalization.{u, v} A).op
      (HomologicalComplex.quasiIso (ModuleCat.{max u v} (ULift.{v} A)) (ComplexShape.up ℤ)).op
      (homComplexInto (ULift.{v} A) J ⋙ scalarLocalization.{u, v} A)
      (Dualizing.dualizingDerivedHomFunctor.{u, v} A ((scalarLocalization.{u, v} A).obj J)) :=
    ⟨derivedHomModelComparison A J⟩
  exact Localization.liftNatIso (scalarLocalization.{u, v} A).op
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} (ULift.{v} A)) (ComplexShape.up ℤ)).op
    (homComplexInto (ULift.{v} A) (J⟦a⟧) ⋙ scalarLocalization.{u, v} A)
    ((homComplexInto (ULift.{v} A) J ⋙ scalarLocalization.{u, v} A) ⋙
      CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{max u v} A)) a) _ _
    (Functor.isoWhiskerRight (homComplexIntoShiftIso (ULift.{v} A) J a).symm
        (scalarLocalization.{u, v} A) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (homComplexInto (ULift.{v} A) J)
        ((scalarLocalization.{u, v} A).commShiftIso a) ≪≫
      (Functor.associator _ _ _).symm)

end DCAG.DerivedHom.HomShift

namespace Dualizing

open DCAG.DerivedHom DCAG.DerivedHom.HomShift

universe u v

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] DCAG.DerivedHom.HomShift.scalarEquivalenceCommShift

variable (A : Type u) [CommRing A]

/-- Let the K-injective complex `J` represent `Ω`. Then `RHom_A(K, Ω⟦i⟧) = RHom_A(K, Ω)⟦i⟧`,
naturally in `K`. -/
def dualizingDerivedHomShiftIsoOfModel (J : Model.Complex (ULift.{v} A)) [J.IsKInjective]
    (i : ℤ) {Ω : DerivedCategory (ModuleCat.{max u v} A)}
    (rho : Ω ≅ (scalarLocalization.{u, v} A).obj J) :
    dualizingDerivedHomFunctor.{u, v} A
        ((CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{max u v} A)) i).obj Ω) ≅
      dualizingDerivedHomFunctor.{u, v} A Ω ⋙
        CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{max u v} A)) i :=
  let Phi := (Functor.curry.obj (derivedHomAdjunctionOverRing.{u, v, max u v + 1} A).hom).flip
  Phi.mapIso
      ((CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{max u v} A)) i).mapIso rho ≪≫
        (((scalarLocalization.{u, v} A).commShiftIso i).app J).symm) ≪≫
    derivedHomShiftIsoOfModel A J i ≪≫
    Functor.isoWhiskerRight (Phi.mapIso rho).symm
      (CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{max u v} A)) i)

/-- The isomorphism `RHom_A(K, Ω⟦i⟧) = RHom_A(K, Ω)⟦i⟧`, natural in `K`. -/
def dualizingDerivedHomShiftIso (Ω : DerivedCategory (ModuleCat.{max u v} A)) (i : ℤ) :
    dualizingDerivedHomFunctor.{u, v} A
        ((CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{max u v} A)) i).obj Ω) ≅
      dualizingDerivedHomFunctor.{u, v} A Ω ⋙
        CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{max u v} A)) i := by
  have h := exists_isKInjective_model
    ((derivedScalarEquivalence.{u, v} A).inverse.obj Ω)
  have hJ : h.choose.IsKInjective := h.choose_spec.1
  exact dualizingDerivedHomShiftIsoOfModel A h.choose i
    (((derivedScalarEquivalence.{u, v} A).counitIso.app Ω).symm ≪≫
      (derivedScalarEquivalence.{u, v} A).functor.mapIso h.choose_spec.2.some.symm)

end Dualizing
