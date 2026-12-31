/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DerivedHomDuality/ExtComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.HomShift.DerivedShift

/-!
# Ext is the cohomology of derived Hom

Let `A` be a commutative ring and `ω` an object of `D(A)`. Then
`Hom_{D(A)}(K, ω[i]) ≅ H^i(RHom_A(K, ω))` as `A`-modules, naturally in `K`. For a module `M` in
degree zero this is `Ext^i_A(M, ω) ≅ H^i(RHom_A(M, ω))`.

## Main definitions

* `DCAG.DerivedHom.ExtComparison.homZeroLinearEquivOverRing`: the morphisms from the unit to
  `RHom_A(K, M)` are the morphisms `K ⟶ M`
* `DCAG.DerivedHom.ExtComparison.unitIsoSingle`: the unit is `A` in degree zero
* `DCAG.DerivedHom.ExtComparison.extCohomologyComparisonIso`: the isomorphism above on `D(A)`
* `Dualizing.extIntoOmegaAtIso`, `Dualizing.extIntoOmegaAtLinearEquiv`: the isomorphism for modules

## Main results

* `DCAG.DerivedHom.ExtComparison.derivedHom_map_smul_id_left`: `RHom_A` is `A`-linear in the source
* `Dualizing.extIntoOmegaAtLinearEquiv_naturality`: the isomorphism for modules is natural

## Implementation notes

The tensor-Hom adjunction is an isomorphism of groups by definition. That it is `A`-linear is proved
here, on complexes.

## References

* [Stacks Project, Tag 0A7C](https://stacks.math.columbia.edu/tag/0A7C)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0A64](https://stacks.math.columbia.edu/tag/0A64)
* [Stacks Project, Tag 06XS](https://stacks.math.columbia.edu/tag/06XS)
-/
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CochainComplex
open CochainComplex.HomComplex

namespace DCAG.DerivedHom.ExtComparison

universe u v

/-- The composition with the multiplication by `a` on the source is the multiplication by `a` on the
Hom complex. -/
theorem precomp_smul_id (R : Type*) [CommRing R] (L M : CochainComplex (ModuleCat R) ℤ) (a : R) :
    DCAG.HomComplex.TensorHomMap.precomp R L L M (a • 𝟙 L) = a • 𝟙 (CochainComplex.HomComplexR R L
      M) := by
  have hof : Cochain.ofHom (a • 𝟙 L) = a • Cochain.ofHom (𝟙 L) := by
    ext p q
    simp [Cochain.ofHom]
  have key : ∀ (n : ℤ) (z : Cochain L M n),
      (Cochain.ofHom (a • 𝟙 L)).comp z (zero_add n) = a • z := by
    intro n z
    rw [hof, Cochain.smul_comp]
    simp
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
  exact key n z

/-- A linear functor preserves the multiplication by a scalar. -/
private theorem functor_map_smul_id {R : Type*} [Ring R] {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [Linear R C] [Linear R D] (F : C ⥤ D) [F.Linear R] (r : R)
    (X : C) : F.map (r • 𝟙 X) = r • 𝟙 (F.obj X) := by
  rw [Functor.Linear.map_smul, F.map_id]

variable (A : Type u) [CommRing A]

attribute [local instance] HasDerivedCategory.standard

/-- The restriction of scalars along `ULift A ≃+* A` preserves the multiplication by a scalar on a
complex. -/
theorem scalarComplex_map_smul_id
    (Z : CochainComplex (ModuleCat.{max u v} (ULift.{v} A)) ℤ) (b : ULift.{v} A) :
    ((uliftModuleEquivalence.{u, max u v, v} A).functor.mapHomologicalComplex
        (ComplexShape.up ℤ)).map (b • 𝟙 Z) =
      b.down • 𝟙 (((uliftModuleEquivalence.{u, max u v, v} A).functor.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Z) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ rfl)

/-- The restriction of scalars along `ULift A ≃+* A` on derived categories preserves the
multiplication by a scalar. -/
theorem mapDerivedCategory_map_smul_id_Q
    (Z : CochainComplex (ModuleCat.{max u v} (ULift.{v} A)) ℤ) (b : ULift.{v} A) :
    (uliftModuleEquivalence.{u, max u v, v} A).functor.mapDerivedCategory.map
        (b • 𝟙 (DerivedCategory.Q.obj Z)) =
      b.down • 𝟙 ((uliftModuleEquivalence.{u, max u v, v} A).functor.mapDerivedCategory.obj
        (DerivedCategory.Q.obj Z)) := by
  have hnat :=
    (uliftModuleEquivalence.{u, max u v, v} A).functor.mapDerivedCategoryFactors.hom.naturality
      (b • 𝟙 Z)
  simp only [Functor.comp_map] at hnat
  rw [functor_map_smul_id DerivedCategory.Q, scalarComplex_map_smul_id.{u, v} A Z b,
    functor_map_smul_id DerivedCategory.Q] at hnat
  have h2 : ((uliftModuleEquivalence.{u, max u v, v} A).functor.mapDerivedCategoryFactors.hom.app
        Z) ≫ (b.down • 𝟙 _) ≫
      ((uliftModuleEquivalence.{u, max u v, v} A).functor.mapDerivedCategoryFactors.inv.app Z) =
      (uliftModuleEquivalence.{u, max u v, v} A).functor.mapDerivedCategory.map
        (b • 𝟙 (DerivedCategory.Q.obj Z)) := by
    rw [← Category.assoc]
    simp only [Functor.comp_obj]
    rw [← hnat, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rw [← h2]
  simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Iso.hom_inv_id_app,
    Functor.comp_obj]

/-- The equivalence of `D(ULift A)` with `D(A)` preserves the multiplication by a scalar. -/
theorem scalarEquivalence_functor_map_smul_id_Q
    (Z : CochainComplex (ModuleCat.{max u v} (ULift.{v} A)) ℤ) (b : ULift.{v} A) :
    (derivedScalarEquivalence.{u, v} A).functor.map (b • 𝟙 (DerivedCategory.Q.obj Z)) =
      b.down • 𝟙 ((derivedScalarEquivalence.{u, v} A).functor.obj (DerivedCategory.Q.obj Z)) :=
  mapDerivedCategory_map_smul_id_Q.{u, v} A Z b

open DCAG.DerivedHom.HomShift

/-- The functor `RHom_A` takes the multiplication by `a` on the source to that on the value, for a
K-injective target. -/
theorem derivedHom_map_smul_id_left_model (L J : Model.Complex (ULift.{v} A)) [J.IsKInjective]
    (a : A) :
    (derivedHomAdjunctionOverRing.{u, v, max u v + 1} A).hom.map
        ((a • 𝟙 ((scalarLocalization.{u, v} A).obj L)).op,
          𝟙 ((scalarLocalization.{u, v} A).obj J)) =
      a • 𝟙 ((derivedHomAdjunctionOverRing.{u, v, max u v + 1} A).hom.obj
        (Opposite.op ((scalarLocalization.{u, v} A).obj L),
          (scalarLocalization.{u, v} A).obj J)) := by
  have hnat := derivedHomModelIso_naturality.{u, v} A L L J ((ULift.up a) • 𝟙 L)
  rw [functor_map_smul_id DerivedCategory.Q,
    scalarEquivalence_functor_map_smul_id_Q.{u, v} A L (ULift.up a),
    precomp_smul_id (ULift.{v} A) L J (ULift.up a),
    functor_map_smul_id DerivedCategory.Q,
    scalarEquivalence_functor_map_smul_id_Q.{u, v} A
      (CochainComplex.HomComplexR (ULift.{v} A) L J) (ULift.up a)] at hnat
  dsimp only at hnat
  refine (cancel_mono (derivedHomModelIso.{u, v} A L J).hom).mp ?_
  dsimp only [scalarLocalization, Functor.comp_obj]
  rw [hnat]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- Every object of `D(A)` is the restriction of scalars of a complex of `ULift A`-modules. -/
theorem exists_scalarLocalization_iso (K : DerivedCategory (ModuleCat.{max u v} A)) :
    ∃ L : Model.Complex (ULift.{v} A), Nonempty (K ≅ (scalarLocalization.{u, v} A).obj L) :=
  ⟨DerivedCategory.Q.objPreimage ((derivedScalarEquivalence.{u, v} A).inverse.obj K),
    ⟨((derivedScalarEquivalence.{u, v} A).counitIso.app K).symm ≪≫
      (derivedScalarEquivalence.{u, v} A).functor.mapIso
        (DerivedCategory.Q.objObjPreimageIso
          ((derivedScalarEquivalence.{u, v} A).inverse.obj K)).symm⟩⟩

/-- Every object of `D(A)` is the restriction of scalars of a K-injective complex of
`ULift A`-modules. -/
theorem exists_kInjective_scalarLocalization_iso
    (Ω : DerivedCategory (ModuleCat.{max u v} A)) :
    ∃ J : Model.Complex (ULift.{v} A), J.IsKInjective ∧
      Nonempty (Ω ≅ (scalarLocalization.{u, v} A).obj J) := by
  obtain ⟨J, hJ, ⟨iJ⟩⟩ :=
    exists_isKInjective_model ((derivedScalarEquivalence.{u, v} A).inverse.obj Ω)
  exact ⟨J, hJ, ⟨((derivedScalarEquivalence.{u, v} A).counitIso.app Ω).symm ≪≫
    (derivedScalarEquivalence.{u, v} A).functor.mapIso iJ.symm⟩⟩

/-- If a contravariant functor preserves the multiplication by a scalar on an object, it does so on
an isomorphic object. -/
theorem map_op_smul_id_of_iso {R S : Type*} [Ring R] [Ring S] {C D : Type*} [Category C]
    [Category D] [Preadditive C] [Preadditive D] [Linear R C] [Linear S D] (G : Cᵒᵖ ⥤ D)
    {X X' : C} (φ : X ≅ X') (r : R) (s : S)
    (h : G.map (r • 𝟙 X').op = s • 𝟙 (G.obj (Opposite.op X'))) :
    G.map (r • 𝟙 X).op = s • 𝟙 (G.obj (Opposite.op X)) := by
  have hx : (r • 𝟙 X) = φ.hom ≫ (r • 𝟙 X') ≫ φ.inv := by
    simp [Linear.comp_smul, Linear.smul_comp]
  rw [hx, CategoryTheory.op_comp, CategoryTheory.op_comp, G.map_comp, G.map_comp, h]
  simp only [Linear.comp_smul, Linear.smul_comp, Category.comp_id, ← G.map_comp,
    ← CategoryTheory.op_comp, Iso.hom_inv_id, CategoryTheory.op_id,
    CategoryTheory.Functor.map_id]

/-- If a functor preserves the multiplication by a scalar, then so does an isomorphic functor. -/
theorem map_smul_id_of_natIso {S : Type*} [Ring S] {C D : Type*} [Category C] [Category D]
    [Preadditive D] [Linear S D] {G G' : C ⥤ D} (τ : G ≅ G') {X : C} (f : X ⟶ X) (s : S)
    (h : G'.map f = s • 𝟙 (G'.obj X)) : G.map f = s • 𝟙 (G.obj X) := by
  have hn := τ.hom.naturality f
  rw [h] at hn
  refine (cancel_mono ((τ.app X).hom)).mp ?_
  rw [show (τ.app X).hom = τ.hom.app X from rfl, hn]
  simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]

/-- The functor `RHom_A(-, ω)` takes the multiplication by `a` to that on the value, for a
K-injective `ω`. -/
theorem dualizingDerivedHomFunctor_map_smul_id_kInjective (J : Model.Complex (ULift.{v} A))
    [J.IsKInjective] (K : DerivedCategory (ModuleCat.{max u v} A)) (a : A) :
    (Dualizing.dualizingDerivedHomFunctor.{u, v} A ((scalarLocalization.{u, v} A).obj J)).map
        (a • 𝟙 K).op =
      a • 𝟙 ((Dualizing.dualizingDerivedHomFunctor.{u, v} A
        ((scalarLocalization.{u, v} A).obj J)).obj (Opposite.op K)) := by
  obtain ⟨L, ⟨φ⟩⟩ := exists_scalarLocalization_iso.{u, v} A K
  exact map_op_smul_id_of_iso _ φ a a (derivedHom_map_smul_id_left_model.{u, v} A L J a)

/-- The functor `RHom_A(-, Ω)` takes the multiplication by `a` to that on the value. -/
theorem dualizingDerivedHomFunctor_map_smul_id
    (K Ω : DerivedCategory (ModuleCat.{max u v} A)) (a : A) :
    (Dualizing.dualizingDerivedHomFunctor.{u, v} A Ω).map (a • 𝟙 K).op =
      a • 𝟙 ((Dualizing.dualizingDerivedHomFunctor.{u, v} A Ω).obj (Opposite.op K)) := by
  obtain ⟨J, hJ, ⟨ρ⟩⟩ := exists_kInjective_scalarLocalization_iso.{u, v} A Ω
  have := hJ
  exact map_smul_id_of_natIso
    ((Functor.curry.obj (derivedHomAdjunctionOverRing.{u, v, max u v + 1} A).hom).flip.mapIso ρ)
    ((a • 𝟙 K).op) a (dualizingDerivedHomFunctor_map_smul_id_kInjective.{u, v} A J K a)

/-- The functor `RHom_A` is `A`-linear in the source. -/
theorem derivedHom_map_smul_id_left (K Ω : DerivedCategory (ModuleCat.{max u v} A)) (a : A) :
    (derivedHomAdjunctionOverRing.{u, v, max u v + 1} A).hom.map ((a • 𝟙 K).op, 𝟙 Ω) =
      a • 𝟙 ((derivedHomAdjunctionOverRing.{u, v, max u v + 1} A).hom.obj
        (Opposite.op K, Ω)) :=
  dualizingDerivedHomFunctor_map_smul_id.{u, v} A K Ω a

/-- The unit of the derived tensor product is `A` in degree zero. -/
def unitIsoSingle :
    derivedTensorUnit.{u, v, max u v + 1} A ≅
      (DerivedCategory.singleFunctor (ModuleCat.{max u v} A) 0).obj
        (ModuleCat.of A (ULift.{v} A)) :=
  (uliftModuleEquivalence.{u, max u v, v} A).functor.mapDerivedCategoryFactors.app
      (𝟙_ (Model.Complex (ULift.{v} A))) ≪≫
    DerivedCategory.Q.mapIso
      ((HomologicalComplex.singleMapHomologicalComplex
        (uliftModuleEquivalence.{u, max u v, v} A).functor (ComplexShape.up ℤ) 0).app
          (ModuleCat.of (ULift.{v} A) (ULift.{v} A))) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{max u v} A) 0).app
      (ModuleCat.of A (ULift.{v} A))).symm

/-- The morphisms from the unit to `RHom_A(K, M)` are the morphisms `K ⟶ M`. -/
def homZeroEquivOverRing (K M : DerivedCategory (ModuleCat.{max u v} A)) :
    (derivedTensorUnit.{u, v, max u v + 1} A ⟶
        (derivedHomAdjunctionOverRing.{u, v, max u v + 1} A).hom.obj (Opposite.op K, M)) ≃+
      (K ⟶ M) where
  toFun u := (derivedTensorUnitLeft.{u, v, max u v + 1} A K).inv ≫
    (derivedHomAdjunctionOverRing.{u, v, max u v + 1} A).homEquiv
      (derivedTensorUnit.{u, v, max u v + 1} A) K M u
  invFun g := ((derivedHomAdjunctionOverRing.{u, v, max u v + 1} A).homEquiv
    (derivedTensorUnit.{u, v, max u v + 1} A) K M).symm
      ((derivedTensorUnitLeft.{u, v, max u v + 1} A K).hom ≫ g)
  left_inv u := by simp
  right_inv g := by simp
  map_add' u w := by simp [Preadditive.comp_add]

/-- The isomorphism `homZeroEquivOverRing` is natural in the source. -/
theorem homZeroEquivOverRing_naturality_left
    {K K' M : DerivedCategory (ModuleCat.{max u v} A)} (f : K' ⟶ K)
    (u : derivedTensorUnit.{u, v, max u v + 1} A ⟶
      (derivedHomAdjunctionOverRing.{u, v, max u v + 1} A).hom.obj (Opposite.op K, M)) :
    homZeroEquivOverRing.{u, v} A K' M
        (u ≫ (derivedHomAdjunctionOverRing.{u, v, max u v + 1} A).hom.map (f.op, 𝟙 M)) =
      f ≫ homZeroEquivOverRing.{u, v} A K M u := by
  dsimp only [homZeroEquivOverRing, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [(derivedHomAdjunctionOverRing.{u, v, max u v + 1} A).homEquiv_dinaturality]
  have h := derivedTensorUnitLeft_natural.{u, v, max u v + 1} A f
  refine (cancel_epi (derivedTensorUnitLeft.{u, v, max u v + 1} A K').hom).mp ?_
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_assoc]

/-- The isomorphism `homZeroEquivOverRing` is `A`-linear. -/
theorem homZeroEquivOverRing_map_smul (K M : DerivedCategory (ModuleCat.{max u v} A)) (a : A)
    (u : derivedTensorUnit.{u, v, max u v + 1} A ⟶
      (derivedHomAdjunctionOverRing.{u, v, max u v + 1} A).hom.obj (Opposite.op K, M)) :
    homZeroEquivOverRing.{u, v} A K M (a • u) =
      a • homZeroEquivOverRing.{u, v} A K M u := by
  have h1 : a • u = u ≫ (derivedHomAdjunctionOverRing.{u, v, max u v + 1} A).hom.map
      ((a • 𝟙 K).op, 𝟙 M) := by
    rw [derivedHom_map_smul_id_left.{u, v} A K M a, Linear.comp_smul, Category.comp_id]
  rw [h1, homZeroEquivOverRing_naturality_left.{u, v} A (a • 𝟙 K) u, Linear.smul_comp,
    Category.id_comp]

/-- The morphisms from the unit to `RHom_A(K, M)` are the morphisms `K ⟶ M`, as an `A`-linear
isomorphism. -/
def homZeroLinearEquivOverRing (K M : DerivedCategory (ModuleCat.{max u v} A)) :
    (derivedTensorUnit.{u, v, max u v + 1} A ⟶
        (derivedHomAdjunctionOverRing.{u, v, max u v + 1} A).hom.obj (Opposite.op K, M)) ≃ₗ[A]
      (K ⟶ M) :=
  (homZeroEquivOverRing.{u, v} A K M).toLinearEquiv
    (homZeroEquivOverRing_map_smul.{u, v} A K M)

/-- The functors `Hom(1, RHom_A(-, M))` and `Hom(-, M)` with values in `A`-modules are isomorphic.
-/
def homZeroNatIso (M : DerivedCategory (ModuleCat.{max u v} A)) :
    Dualizing.dualizingDerivedHomFunctor.{u, v} A M ⋙
        (linearCoyoneda A (DerivedCategory (ModuleCat.{max u v} A))).obj
          (Opposite.op (derivedTensorUnit.{u, v, max u v + 1} A)) ≅
      (linearYoneda A (DerivedCategory (ModuleCat.{max u v} A))).obj M :=
  NatIso.ofComponents (fun K ↦ (homZeroLinearEquivOverRing.{u, v} A K.unop M).toModuleIso) (by
    intro K K' g
    refine ModuleCat.hom_ext (LinearMap.ext fun u ↦ ?_)
    exact homZeroEquivOverRing_naturality_left.{u, v} A g.unop u)

/-- The homomorphisms from `A` to a module are its elements, in the larger universe. -/
def evalUnitEquiv (N : ModuleCat.{max u v} A) :
    (ModuleCat.of A (ULift.{v} A) ⟶ N) ≃ₗ[A]
      ULift.{max u v + 1} (N : Type (max u v)) :=
  (ModuleCat.homLinearEquiv (S := A)).trans
    (((LinearEquiv.arrowCongr (ULift.moduleEquiv (R := A) (M := A))
        (LinearEquiv.refl A (N : Type (max u v)))).trans
      (LinearMap.ringLmapEquivSelf A A (N : Type (max u v)))).trans
        (ULift.moduleEquiv (R := A) (M := (N : Type (max u v)))).symm)

/-- The value of `evalUnitEquiv` is the value on `1`. -/
@[simp] theorem evalUnitEquiv_apply (N : ModuleCat.{max u v} A)
    (f : ModuleCat.of A (ULift.{v} A) ⟶ N) :
    evalUnitEquiv.{u, v} A N f = ULift.up (f.hom (ULift.up 1)) := rfl

/-- The functors `Hom_{D(A)}(A[0], -)` and `H^0` are isomorphic, in the larger universe. -/
def homologyZeroNatIso :
    (linearCoyoneda A (DerivedCategory (ModuleCat.{max u v} A))).obj
        (Opposite.op ((DerivedCategory.singleFunctor (ModuleCat.{max u v} A) 0).obj
          (ModuleCat.of A (ULift.{v} A)))) ≅
      DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) 0 ⋙
        ModuleCat.uliftFunctor.{max (u + 1) (v + 1), max u v} A :=
  NatIso.ofComponents
    (fun Y ↦ ((DerivedCategory.homologyFromSingleLinearEquiv
        (ModuleCat.of A (ULift.{v} A)) Y 0 A).trans
      (evalUnitEquiv.{u, v} A
        ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) 0).obj Y))).toModuleIso) (by
    intro Y Y' g
    refine ModuleCat.hom_ext (LinearMap.ext fun f ↦ ?_)
    have h := DerivedCategory.homologyFromSingleLinearEquiv_comp
      (ModuleCat.of A (ULift.{v} A)) Y 0 A f g
    change ULift.up (((DerivedCategory.homologyFromSingleLinearEquiv
        (ModuleCat.of A (ULift.{v} A)) Y' 0 A) (f ≫ g)).hom (ULift.up 1)) = _
    rw [h]
    rfl)

/-- The cohomology `H^0` of the shift by `i` is `H^i`. -/
def homologyShiftNatIso (i : ℤ) :
    CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{max u v} A)) i ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) 0 ≅
      DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i :=
  (DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) 0).shiftIso i 0 i (add_zero i)

/-- The functors `Hom_{D(A)}(-, ω[i])` and `H^i(RHom_A(-, ω))` are isomorphic, in the larger
universe. -/
def extCohomologyComparisonIso (ω : DerivedCategory (ModuleCat.{max u v} A)) (i : ℤ) :
    (linearYoneda A (DerivedCategory (ModuleCat.{max u v} A))).obj
        ((CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{max u v} A)) i).obj ω) ≅
      Dualizing.dualizingDerivedHomFunctor.{u, v} A ω ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i ⋙
          ModuleCat.uliftFunctor.{max (u + 1) (v + 1), max u v} A :=
  (homZeroNatIso.{u, v} A
      ((CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{max u v} A)) i).obj ω)).symm ≪≫
    Functor.isoWhiskerRight (Dualizing.dualizingDerivedHomShiftIso.{u, v} A ω i)
      ((linearCoyoneda A (DerivedCategory (ModuleCat.{max u v} A))).obj
        (Opposite.op (derivedTensorUnit.{u, v, max u v + 1} A))) ≪≫
    Functor.isoWhiskerLeft
      (Dualizing.dualizingDerivedHomFunctor.{u, v} A ω ⋙
        CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{max u v} A)) i)
      ((linearCoyoneda A (DerivedCategory (ModuleCat.{max u v} A))).mapIso
          (unitIsoSingle.{u, v} A).symm.op ≪≫
        homologyZeroNatIso.{u, v} A) ≪≫
    Functor.isoWhiskerLeft (Dualizing.dualizingDerivedHomFunctor.{u, v} A ω)
      (Functor.isoWhiskerRight (homologyShiftNatIso.{u, v} A i)
        (ModuleCat.uliftFunctor.{max (u + 1) (v + 1), max u v} A))

end DCAG.DerivedHom.ExtComparison

namespace Dualizing

universe u v

variable (A : Type u) [CommRing A]

attribute [local instance] HasDerivedCategory.standard

/-- The functors `Ext^i_A(-, ω)` and `H^i(RHom_A(-, ω))` on modules are isomorphic, in the larger
universe. -/
def extIntoOmegaAtIso (ω : DerivedCategory (ModuleCat.{max u v} A)) (i : ℤ) :
    extIntoOmegaAt.{u, v} A ω i ≅
      (DerivedCategory.singleFunctor (ModuleCat.{max u v} A) 0).op ⋙
        dualizingDerivedHomFunctor.{u, v} A ω ⋙
          DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i ⋙
            ModuleCat.uliftFunctor.{max (u + 1) (v + 1), max u v} A :=
  Functor.isoWhiskerLeft (DerivedCategory.singleFunctor (ModuleCat.{max u v} A) 0).op
    (DCAG.DerivedHom.ExtComparison.extCohomologyComparisonIso.{u, v} A ω i)

/-- The isomorphism `Ext^i_A(M, ω) ≅ H^i(RHom_A(M, ω))` of `A`-modules. -/
def extIntoOmegaAtLinearEquiv (ω : DerivedCategory (ModuleCat.{max u v} A)) (i : ℤ)
    (M : ModuleCat.{max u v} A) :
    ((DerivedCategory.singleFunctor (ModuleCat.{max u v} A) 0).obj M ⟶
        (CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{max u v} A)) i).obj ω) ≃ₗ[A]
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).obj
        ((dualizingDerivedHomFunctor.{u, v} A ω).obj
          (.op ((DerivedCategory.singleFunctor (ModuleCat.{max u v} A) 0).obj M)))) :=
  ((extIntoOmegaAtIso.{u, v} A ω i).app (.op M)).toLinearEquiv.trans ULift.moduleEquiv

/-- The isomorphism `Ext^i_A(M, ω) ≅ H^i(RHom_A(M, ω))` is natural in `M`. -/
theorem extIntoOmegaAtLinearEquiv_naturality
    (ω : DerivedCategory (ModuleCat.{max u v} A)) (i : ℤ)
    {M N : ModuleCat.{max u v} A} (f : M ⟶ N)
    (x : (DerivedCategory.singleFunctor (ModuleCat.{max u v} A) 0).obj N ⟶
      (CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{max u v} A)) i).obj ω) :
    extIntoOmegaAtLinearEquiv.{u, v} A ω i M
        ((DerivedCategory.singleFunctor (ModuleCat.{max u v} A) 0).map f ≫ x) =
      (DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).map
        ((dualizingDerivedHomFunctor.{u, v} A ω).map
          ((DerivedCategory.singleFunctor (ModuleCat.{max u v} A) 0).map f).op)
        (extIntoOmegaAtLinearEquiv.{u, v} A ω i N x) := by
  have h := ConcreteCategory.congr_hom ((extIntoOmegaAtIso.{u, v} A ω i).hom.naturality f.op) x
  exact congrArg ULift.down h

end Dualizing
