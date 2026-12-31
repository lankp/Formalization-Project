/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/RelativelyPerfect/Tensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Module.StablyFree.Basic
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.RelativelyPerfect
public import Preliminaries.MoreOnAlgebra.TorAmplitude.DerivedComparison

/-!
# Relatively perfect objects have finite complexes of relatively flat modules

Let `R → A` be flat of finite presentation. An object of `D(A)` that is perfect relative to `R` is
represented by a finite complex of `A`-modules that are flat over `R` and finitely presented over
`A`. An object with such a complex has finite Tor dimension over `R`.

The derived tensor product over `R` is given by its universal property. The universes of the rings
and the modules are independent.

## Main definitions

* `PseudoCoherence.derivedTensorScalarLiftIso`: the derived tensor product with a module and the
  lift of `R` to the universe of the modules

## Main results

* `PseudoCoherence.exists_bounded_relativelyFlat_representative`: the first statement above
* `PseudoCoherence.hasFiniteTorDimension_of_bounded_relativelyFlat`: the second statement above

## References

* [Stacks Project, Tag 0DHS](https://stacks.math.columbia.edu/tag/0DHS)
* [Stacks Project, Tag 0DHU](https://stacks.math.columbia.edu/tag/0DHU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

open scoped TensorProduct

namespace PseudoCoherence

universe u v w

attribute [local instance] HasDerivedCategory.standard

open DCAG.TorAmplitude

section ScalarLift

variable {R : Type u} [CommRing R]

/-- The cohomology of a complex vanishes if and only if that of its lift to `ULift R` does. -/
private lemma isZero_homology_scalarLift_iff
    (C : CochainComplex (ModuleCat.{max u v} R) ℤ) (i : ℤ) :
    IsZero ((((scalarLift.{u, v} (R := R)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj C).homology i) ↔ IsZero (C.homology i) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact IsZero.of_full_of_faithful_of_isZero (scalarLift.{u, v} (R := R)) _
      (h.of_iso ((C.sc i).mapHomologyIso (scalarLift.{u, v} (R := R))).symm)
  · exact ((scalarLift.{u, v} (R := R)).map_isZero h).of_iso
      ((C.sc i).mapHomologyIso (scalarLift.{u, v} (R := R)))

/-- The tensor product of a complex with a module commutes with the lift to `ULift R`. -/
noncomputable def tensorScalarLiftComplexIso (N : ModuleCat.{max u v} R) :
    (scalarLift.{u, v} (R := R)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (tensorModuleRight ((scalarLift.{u, v} (R := R)).obj N)).mapHomologicalComplex
          (ComplexShape.up ℤ) ≅
      (tensorModuleRight N).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (scalarLift.{u, v} (R := R)).mapHomologicalComplex (ComplexShape.up ℤ) :=
  Functor.mapHomologicalComplexCompIso
      (Iso.refl (scalarLift.{u, v} (R := R) ⋙
        tensorModuleRight ((scalarLift.{u, v} (R := R)).obj N))) (ComplexShape.up ℤ) ≪≫
    (Functor.mapHomologicalComplexCompIso (tensorScalarLiftIso N) (ComplexShape.up ℤ)).symm

/-- The derived tensor product over `ULift R` on the lift of a complex, with the map to the lift of
the tensor product. -/
noncomputable def liftTermwiseDerivedCounit (N : ModuleCat.{max u v} R) :
    DerivedCategory.Q ⋙ ((scalarLift.{u, v} (R := R)).mapDerivedCategory ⋙
        termwiseDerived ((scalarLift.{u, v} (R := R)).obj N)) ⟶
      (scalarLift.{u, v} (R := R)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (tensorModuleRight ((scalarLift.{u, v} (R := R)).obj N)).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (scalarLift.{u, v} (R := R)).mapDerivedCategoryFactors.hom _ ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ (termwiseDerivedCounit ((scalarLift.{u, v} (R := R)).obj N))

/-- The derived tensor product over `ULift R` on the lift of a complex is a left derived functor. -/
theorem isLeftDerivedFunctor_liftTermwiseDerivedCounit (N : ModuleCat.{max u v} R) :
    ((scalarLift.{u, v} (R := R)).mapDerivedCategory ⋙
      termwiseDerived ((scalarLift.{u, v} (R := R)).obj N)).IsLeftDerivedFunctor
        (liftTermwiseDerivedCounit N)
        (HomologicalComplex.quasiIso (ModuleCat.{max u v} R) (ComplexShape.up ℤ)) := by
  let G := scalarLift.{u, v} (R := R)
  apply (LocalizerMorphism.isLeftDerivedFunctor_iff_precomp
    (G.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism (ComplexShape.up ℤ))
    DerivedCategory.Q DerivedCategory.Q G.mapDerivedCategory G.mapDerivedCategoryFactors.symm
    (liftTermwiseDerivedCounit N) (termwiseDerivedCounit (G.obj N)) (Iso.refl _) (Iso.refl _) ?_).1
    inferInstance
  ext X
  dsimp [liftTermwiseDerivedCounit, Functor.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism]
  simp only [Category.id_comp, Category.comp_id]
  exact (Category.id_comp _).symm

/-- The lift to `ULift R` of the derived tensor product with a module, given by its universal
property, is the derived tensor product over `ULift R`. -/
noncomputable def derivedTensorScalarLiftIso
    (L : DerivedCategory (ModuleCat.{max u v} R) ⥤ DerivedCategory (ModuleCat.{max u v} R))
    (N : ModuleCat.{max u v} R)
    (α : DerivedCategory.Q ⋙ L ⟶
      (tensorModuleRight N).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [L.IsLeftDerivedFunctor α
      (HomologicalComplex.quasiIso (ModuleCat.{max u v} R) (ComplexShape.up ℤ))] :
    L ⋙ (scalarLift.{u, v} (R := R)).mapDerivedCategory ≅
      (scalarLift.{u, v} (R := R)).mapDerivedCategory ⋙
        termwiseDerived ((scalarLift.{u, v} (R := R)).obj N) := by
  have := isLeftDerivedFunctor_liftTermwiseDerivedCounit.{u, v} N
  let τ :
      ((tensorModuleRight N).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) ⋙
        (scalarLift.{u, v} (R := R)).mapDerivedCategory ≅
      (scalarLift.{u, v} (R := R)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (tensorModuleRight ((scalarLift.{u, v} (R := R)).obj N)).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (scalarLift.{u, v} (R := R)).mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (tensorScalarLiftComplexIso N).symm _ ≪≫
      Functor.associator _ _ _
  exact Functor.leftDerivedNatIso _ _
    ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α _) (liftTermwiseDerivedCounit N)
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} R) (ComplexShape.up ℤ)) τ

variable
  (derivedTensor : DerivedCategory (ModuleCat.{max u v} R) ⥤
      DerivedCategory (ModuleCat.{max u v} R) ⥤ DerivedCategory (ModuleCat.{max u v} R))
  (comparison : ∀ N : ModuleCat.{max u v} R,
    DerivedCategory.Q ⋙ derivedTensor.flip.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{max u v} R) 0).obj N) ⟶
      (tensorModuleRight N).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (isLeftDerived : ∀ N : ModuleCat.{max u v} R,
    (derivedTensor.flip.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{max u v} R) 0).obj N)).IsLeftDerivedFunctor
        (comparison N)
        (HomologicalComplex.quasiIso (ModuleCat.{max u v} R) (ComplexShape.up ℤ)))

include comparison isLeftDerived in
/-- Let `P` be a bounded above complex of flat modules. The lift to `ULift R` of the derived tensor
product of `P` with a module is the tensor product of the lifts. -/
private lemma nonempty_derivedTensor_iso_of_flat (P : CochainComplex (ModuleCat.{max u v} R) ℤ)
    (hbounded : ∃ n : ℤ, ∀ j : ℤ, n < j → IsZero (P.X j))
    (hflat : ∀ j : ℤ, Module.Flat R (P.X j)) (N : ModuleCat.{max u v} R) :
    Nonempty ((scalarLift.{u, v} (R := R)).mapDerivedCategory.obj
        ((derivedTensor.obj (DerivedCategory.Q.obj P)).obj
          ((DerivedCategory.singleFunctor (ModuleCat.{max u v} R) 0).obj N)) ≅
      DerivedCategory.Q.obj (((tensorModuleRight ((scalarLift.{u, v} (R := R)).obj N)
        ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((scalarLift.{u, v} (R := R)).mapHomologicalComplex (ComplexShape.up ℤ)).obj P))) := by
  have := isLeftDerived N
  let G := scalarLift.{u, v} (R := R)
  let P' := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  obtain ⟨n, hn⟩ := hbounded
  have hf (j : ℤ) : Module.Flat (ULift.{v} R) (P'.X j) := by
    change Module.Flat (ULift.{v} R) (P.X j)
    rw [Module.Flat.ulift_left_iff]
    exact hflat j
  have := isIso_termwiseDerivedCounit_app_of_flat (G.obj N) P'
    ⟨n, fun j hj ↦ G.map_isZero (hn j hj)⟩ hf
  exact ⟨(derivedTensorScalarLiftIso (derivedTensor.flip.obj _) N (comparison N)).app _ ≪≫
    (termwiseDerived (G.obj N)).mapIso (G.mapDerivedCategoryFactors.app P) ≪≫
      asIso ((termwiseDerivedCounit (G.obj N)).app P')⟩

include comparison isLeftDerived in
/-- Let `P` be a bounded above complex of flat modules. The cohomology of the derived tensor product
of `P` with a module `N` vanishes if and only if that of the complex `P ⊗ N` does. -/
private lemma isZero_homology_derivedTensor_iff
    (P : CochainComplex (ModuleCat.{max u v} R) ℤ)
    (hbounded : ∃ n : ℤ, ∀ j : ℤ, n < j → IsZero (P.X j))
    (hflat : ∀ j : ℤ, Module.Flat R (P.X j)) (N : ModuleCat.{max u v} R) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) i).obj
        ((derivedTensor.obj (DerivedCategory.Q.obj P)).obj
          ((DerivedCategory.singleFunctor (ModuleCat.{max u v} R) 0).obj N))) ↔
      IsZero ((((tensorModuleRight N).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P).homology i) := by
  obtain ⟨e⟩ := nonempty_derivedTensor_iso_of_flat derivedTensor comparison isLeftDerived P hbounded
    hflat N
  let E := (DerivedCategory.homologyFunctor (ModuleCat.{max u v} (ULift.{v} R)) i).mapIso e ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{max u v} (ULift.{v} R)) i).app _ ≪≫
    HomologicalComplex.homologyMapIso ((tensorScalarLiftComplexIso N).app P) i
  rw [← scalarLift_map_isZero_homology_iff, ← isZero_homology_scalarLift_iff]
  exact ⟨fun h ↦ h.of_iso E.symm, fun h ↦ h.of_iso E⟩

/-- A complex of flat modules in the degrees `[a, b]` has Tor amplitude in `[a, b]`. See also [SGA,
6 I 5.8.4]. -/
private lemma hasTorAmplitude_of_bounded_flat
    (P : CochainComplex (ModuleCat.{max u v} R) ℤ) (a b : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b] (hflat : ∀ j : ℤ, Module.Flat R (P.X j)) :
    HasTorAmplitude derivedTensor comparison isLeftDerived (DerivedCategory.Q.obj P) a b := by
  intro N i hi
  refine (isZero_homology_derivedTensor_iff derivedTensor comparison isLeftDerived P
    ⟨b, fun j hj ↦ P.isZero_of_isStrictlyLE b j hj⟩ hflat N i).2 ?_
  have hi' : i < a ∨ b < i := by simpa only [Set.mem_Icc, not_and_or, not_le] using hi
  have hz : IsZero (P.X i) := by
    rcases hi' with h | h
    · exact P.isZero_of_isStrictlyGE a i h
    · exact P.isZero_of_isStrictlyLE b i h
  exact ShortComplex.isZero_homology_of_isZero_X₂ _ ((tensorModuleRight N).map_isZero hz)

/-- Let `P` be a bounded above complex of flat modules with Tor amplitude in `[a, b]`. The
cohomology of the complex `P ⊗ N` vanishes outside `[a, b]`. -/
private lemma isZero_homology_tensor_of_torAmplitude
    (P : CochainComplex (ModuleCat.{max u v} R) ℤ) (a b : ℤ)
    (hbounded : ∃ n : ℤ, ∀ j : ℤ, n < j → IsZero (P.X j))
    (hflat : ∀ j : ℤ, Module.Flat R (P.X j))
    (hamp : HasTorAmplitude derivedTensor comparison isLeftDerived (DerivedCategory.Q.obj P) a b)
    (N : ModuleCat.{max u v} R) (i : ℤ) (hi : i < a ∨ b < i) :
    IsZero ((((tensorModuleRight N).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P).homology i) :=
  (isZero_homology_derivedTensor_iff derivedTensor comparison isLeftDerived P hbounded hflat
      N i).1
    (hamp N i (by simpa only [Set.mem_Icc, not_and_or, not_le] using hi))

/-- Isomorphic objects have the same Tor amplitude. -/
private lemma hasTorAmplitude_of_iso
    {X Y : DerivedCategory (ModuleCat.{max u v} R)} (e : X ≅ Y) {a b : ℤ}
    (h : HasTorAmplitude derivedTensor comparison isLeftDerived X a b) :
    HasTorAmplitude derivedTensor comparison isLeftDerived Y a b := fun N i hi ↦
  (h N i hi).of_iso
    ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) i).mapIso
      ((derivedTensor.mapIso e).app
        ((DerivedCategory.singleFunctor (ModuleCat.{max u v} R) 0).obj N))).symm

end ScalarLift

/-- If `A` is flat over `R`, a flat `A`-module is flat over `R`. -/
lemma flat_restrictScalars {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Flat R A] (X : ModuleCat.{w} A) [Module.Flat A X] :
    Module.Flat R ((ModuleCat.restrictScalars (algebraMap R A)).obj X) := by
  let Y := (ModuleCat.restrictScalars (algebraMap R A)).obj X
  have : Module.Flat A Y := ‹Module.Flat A X›
  have : IsScalarTower R A Y := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact Module.Flat.trans R A Y

/-- If a complex vanishes above `b`, then so does its truncation `τ^{≥ a}`. -/
lemma truncGE_isStrictlyLE {C : Type*} [Category C] [Abelian C]
    (P : CochainComplex C ℤ) (a b : ℤ) [P.IsStrictlyLE b] :
    (P.truncGE a).IsStrictlyLE b := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  have : Epi ((P.πTruncGE a).f i) := by
    unfold CochainComplex.πTruncGE
    infer_instance
  exact IsZero.of_epi ((P.πTruncGE a).f i) (P.isZero_of_isStrictlyLE b i hi)

/-- The term of `τ^{≥ a} P` in degree `a` is the cokernel of the differential to degree `a`. -/
noncomputable def truncGEXIsoCokernel {C : Type*} [Category C] [Abelian C]
    (P : CochainComplex C ℤ) (a : ℤ) : (P.truncGE a).X a ≅ cokernel (P.d (a - 1) a) :=
  P.truncGEXIsoOpcycles a ≪≫
    IsColimit.coconePointUniqueUpToIso (P.opcyclesIsCokernel (a - 1) a (by simp))
      (colimit.isColimit _)

/-- The cokernel of a morphism from a finite to a finitely presented module is finitely presented.
-/
lemma finitePresentation_cokernel {A : Type u} [Ring A]
    {M N : ModuleCat.{v} A} [Module.Finite A M] [Module.FinitePresentation A N] (f : M ⟶ N) :
    Module.FinitePresentation A (cokernel f : ModuleCat.{v} A) := by
  have : Module.FinitePresentation A (N ⧸ LinearMap.range f.hom) :=
    Module.finitePresentation_of_surjective (LinearMap.range f.hom).mkQ
      (Submodule.mkQ_surjective _) (by
        rw [Submodule.ker_mkQ]
        exact Submodule.fg_range f.hom)
  exact Module.FinitePresentation.of_equiv
    (ModuleCat.cokernelIsoRangeQuotient f).symm.toLinearEquiv

/-- The truncation `τ^{≥ a}` of a complex of finite free modules has finitely presented terms. -/
lemma finitePresentation_truncGE_X {A : Type u} [Ring A] (P : CochainComplex (ModuleCat.{v} A) ℤ)
    (hP : ∀ i, Module.Finite A (P.X i) ∧ Module.Free A (P.X i)) (a i : ℤ) :
    Module.FinitePresentation A ((P.truncGE a).X i) := by
  have (i : ℤ) := (hP i).1
  have (i : ℤ) := (hP i).2
  have (i : ℤ) := Module.finitePresentation_of_projective A (P.X i)
  obtain hi | rfl | hi := lt_trichotomy i a
  · have := ModuleCat.isZero_iff_subsingleton.1 ((P.truncGE a).isZero_of_isStrictlyGE a i hi)
    infer_instance
  · have := finitePresentation_cokernel (P.d (i - 1) i)
    exact .of_equiv (truncGEXIsoCokernel P i).symm.toLinearEquiv
  · exact .of_equiv (P.truncGEXIso a i hi).symm.toLinearEquiv

/-- Let `f : R → A` be a homomorphism of rings and `P` a complex of `A`-modules that are flat over
`R`. If the cokernel of the differential to degree `a` is flat over `R`, then `τ^{≥ a} P` has terms
that are flat over `R`. -/
lemma flat_restrictScalars_truncGE_X {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    (f : R →+* A) (P : CochainComplex (ModuleCat.{max u v w} A) ℤ) (a : ℤ)
    (hflat : ∀ i, Module.Flat R ((ModuleCat.restrictScalars f).obj (P.X i)))
    [Module.Flat R (cokernel ((ModuleCat.restrictScalars f).map (P.d (a - 1) a)) :
      ModuleCat.{max u v w} R)] (i : ℤ) :
    Module.Flat R ((ModuleCat.restrictScalars f).obj ((P.truncGE a).X i)) := by
  let U := ModuleCat.restrictScalars.{max u v w} f
  obtain hi | rfl | hi := lt_trichotomy i a
  · have := ModuleCat.isZero_iff_subsingleton.1
      (U.map_isZero ((P.truncGE a).isZero_of_isStrictlyGE a i hi))
    infer_instance
  · exact .of_linearEquiv (U.mapIso (truncGEXIsoCokernel P i) ≪≫
      PreservesCokernel.iso U (P.d (i - 1) i)).toLinearEquiv
  · have := hflat i
    exact .of_linearEquiv (U.mapIso (P.truncGEXIso a i hi)).toLinearEquiv

/-- A complex of modules has no cohomology below `a` if its restriction of scalars has none. -/
lemma isGE_of_restrictScalars {R : Type u} {A : Type v} [Ring R] [Ring A] (f : R →+* A)
    (P : CochainComplex (ModuleCat.{w} A) ℤ) (a : ℤ)
    (h : ∀ i < a, IsZero ((((ModuleCat.restrictScalars f).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P).homology i)) : P.IsGE a := by
  refine (CochainComplex.isGE_iff _ _).2 fun i hi ↦ ?_
  rw [HomologicalComplex.exactAt_iff]
  exact ((P.sc i).exact_map_iff_of_faithful (ModuleCat.restrictScalars f)).1
    ((HomologicalComplex.exactAt_iff_isZero_homology _ i).2 (h i hi))

section Relative

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [Module.Flat R A] [Algebra.FinitePresentation R A]
  (derivedTensor : DerivedCategory (ModuleCat.{max u v w} R) ⥤
      DerivedCategory (ModuleCat.{max u v w} R) ⥤ DerivedCategory (ModuleCat.{max u v w} R))
  (comparison : ∀ N : ModuleCat.{max u v w} R,
    DerivedCategory.Q ⋙ derivedTensor.flip.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{max u v w} R) 0).obj N) ⟶
      (tensorModuleRight N).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (isLeftDerived : ∀ N : ModuleCat.{max u v w} R,
    (derivedTensor.flip.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{max u v w} R) 0).obj N)).IsLeftDerivedFunctor
        (comparison N)
        (HomologicalComplex.quasiIso (ModuleCat.{max u v w} R) (ComplexShape.up ℤ)))

omit [Module.Flat R A] [Algebra.FinitePresentation R A] in
/-- An object of `D(A)` that is represented by a finite complex of `A`-modules flat over `R` has
finite Tor dimension over `R`. -/
theorem hasFiniteTorDimension_of_bounded_relativelyFlat
    (K : DerivedCategory (ModuleCat.{max u v w} A))
    (P : CochainComplex (ModuleCat.{max u v w} A) ℤ) (a b : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    (hflat : ∀ i : ℤ, Module.Flat R
      ((ModuleCat.restrictScalars (algebraMap R A)).obj (P.X i)))
    (e : K ≅ DerivedCategory.Q.obj P) :
    HasFiniteTorDimension derivedTensor comparison isLeftDerived
      ((ModuleCat.restrictScalars (algebraMap R A)).mapDerivedCategory.obj K) := by
  let U := ModuleCat.restrictScalars (algebraMap R A)
  let PR : CochainComplex (ModuleCat.{max u v w} R) ℤ :=
    (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  have : PR.IsStrictlyGE a := (CochainComplex.isStrictlyGE_iff PR a).mpr
    (fun i hi ↦ U.map_isZero (P.isZero_of_isStrictlyGE a i hi))
  have : PR.IsStrictlyLE b := (CochainComplex.isStrictlyLE_iff PR b).mpr
    (fun i hi ↦ U.map_isZero (P.isZero_of_isStrictlyLE b i hi))
  exact ⟨a, b, hasTorAmplitude_of_iso.{u, max v w} derivedTensor comparison isLeftDerived
    (U.mapDerivedCategory.mapIso e ≪≫ U.mapDerivedCategoryFactors.app P).symm
    (hasTorAmplitude_of_bounded_flat.{u, max v w} derivedTensor comparison isLeftDerived PR a b
      hflat)⟩

/-- Let `R → A` be flat of finite presentation. An object of `D(A)` that is perfect relative to `R`
is represented by a finite complex of `A`-modules that are flat over `R` and finitely presented over
`A`. -/
theorem exists_bounded_relativelyFlat_representative
    (K : DerivedCategory (ModuleCat.{max u v w} A))
    (hK : IsRelativelyPerfect derivedTensor comparison isLeftDerived K) :
    ∃ (P : CochainComplex (ModuleCat.{max u v w} A) ℤ) (a b : ℤ),
      P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧
      (∀ i : ℤ, Module.Flat R
        ((ModuleCat.restrictScalars (algebraMap R A)).obj (P.X i))) ∧
      (∀ i : ℤ, Module.FinitePresentation A (P.X i)) ∧
      Nonempty (K ≅ DerivedCategory.Q.obj P) := by
  obtain ⟨⟨P, hP, ⟨eP⟩⟩, a, b, htor⟩ := hK
  obtain ⟨d, _⟩ := hP.upperBound
  let U := ModuleCat.restrictScalars (algebraMap R A)
  let PR : CochainComplex (ModuleCat.{max u v w} R) ℤ :=
    (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  have hflat (i : ℤ) : Module.Flat R (PR.X i) :=
    have := (hP.finiteFree i).2
    flat_restrictScalars (P.X i)
  have hPR : HasTorAmplitude derivedTensor comparison isLeftDerived
      (DerivedCategory.Q.obj PR) a b :=
    hasTorAmplitude_of_iso.{u, max v w} derivedTensor comparison isLeftDerived
      ((U.mapDerivedCategory.mapIso eP).symm ≪≫ U.mapDerivedCategoryFactors.app P) htor
  have ht := isZero_homology_tensor_of_torAmplitude.{u, max v w} derivedTensor comparison
    isLeftDerived PR a b
    ⟨d, fun j hj ↦ U.map_isZero (P.isZero_of_isStrictlyLE d j hj)⟩ hflat hPR
  have hGE : P.IsGE a := by
    let _ := ModuleCat.liftedModuleMonoidalStruct.{u, max v w} (R := R)
    let _ := ModuleCat.liftedModuleMonoidal.{u, max v w} (R := R)
    refine isGE_of_restrictScalars (algebraMap R A) P a fun i hi ↦ ?_
    let e : ((tensorModuleRight (𝟙_ (ModuleCat.{max u v w} R))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj PR ≅ PR :=
      HomologicalComplex.Hom.isoOfComponents (fun j ↦ ρ_ (PR.X j))
        (fun j k _ ↦ (rightUnitor_naturality (PR.d j k)).symm)
    exact (ht _ i (Or.inl hi)).of_iso (HomologicalComplex.homologyMapIso e i).symm
  have : Module.Flat R (cokernel (U.map (P.d (a - 1) a)) : ModuleCat.{max u v w} R) :=
    cokernel_flat_of_termwise_isZero_homology.{u, max v w} PR a b hflat ht
  exact ⟨P.truncGE a, a, d, inferInstance, truncGE_isStrictlyLE P a d,
    flat_restrictScalars_truncGE_X (algebraMap R A) P a hflat,
    finitePresentation_truncGE_X P hP.finiteFree a,
    ⟨eP.symm ≪≫ asIso (DerivedCategory.Q.map (P.πTruncGE a))⟩⟩

end Relative

end PseudoCoherence
