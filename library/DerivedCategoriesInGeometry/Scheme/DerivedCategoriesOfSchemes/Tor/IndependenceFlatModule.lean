/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/IndependenceFlatModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeIndependence.ComparisonEquations
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChangeTorAmplitude
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomBaseChange.Conservative
import all Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Tor-independent base change of a module that is flat over the base

Let `R → A` and `R → B` be homomorphisms of commutative rings, let `T` be a pushout of that
square, so `T = A ⊗[R] B`, and assume `A` and `B` are Tor independent over `R`. For an
`A`-module `M` which is flat as an `R`-module, extension of scalars along `A → T` already
computes the derived extension of scalars of `M`: no resolution is needed.

## Main results

* `RingTheory.TorIndependence.isIso_comparison_of_kFlat_restrictScalars`: the comparison from
  derived to termwise extension of scalars along `A → T` is invertible on a complex whose
  restriction to `R` is K-flat.
* `RingTheory.TorIndependence.isIso_comparison_single_of_flat`: the comparison from derived to
  termwise extension of scalars along `A → T` is invertible on a module flat over `R`.

## References

* [Stacks Project, Tag 065Z](https://stacks.math.columbia.edu/tag/065Z)
* [Stacks Project, Tag 0661](https://stacks.math.columbia.edu/tag/0661)
* [Stacks Project, Tag 0C0V](https://stacks.math.columbia.edu/tag/0C0V)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars
open AlgebraicGeometry.BaseChangeTorAmplitude
open scoped TensorProduct ChangeOfRings

universe u

namespace RingTheory.TorIndependence

attribute [local instance] extendScalarsAdditive
attribute [local instance_reducible] CochainComplex.extendScalarsLarge
attribute [local instance] HasDerivedCategory.standard

/-- The middle map of a three-fold composite is invertible as soon as the outer two are and the
composite equals an invertible map. -/
private theorem isIso_mid_of_eq {C : Type*} [Category C] {W X Y Z : C}
    {a : W ⟶ X} {b : X ⟶ Y} {c : Y ⟶ Z} {u : W ⟶ Z} (h : a ≫ b ≫ c = u)
    (ha : IsIso a) (hc : IsIso c) (hu : IsIso u) : IsIso b := by
  subst h
  have := IsIso.of_isIso_comp_left a (b ≫ c)
  exact IsIso.of_isIso_comp_right b c

variable {R A B T : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing T]
  [Algebra R A] [Algebra R B] [Algebra R T] [Algebra A T] [Algebra B T]
  [IsScalarTower R A T] [IsScalarTower R B T] [Algebra.IsPushout R A B T]

/-- K-flatness transports along an isomorphism of cochain complexes. -/
private theorem kFlat_of_iso {R₀ : Type u} [CommRing R₀]
    {K L : CochainComplex (ModuleCat.{u} R₀) ℤ} (e : K ≅ L) (hK : K.KFlat) : L.KFlat := by
  intro M hM
  let F :=
    (((CategoryTheory.MonoidalCategory.curriedTensor
      (ModuleCat.{u} R₀)).mapBifunctorHomologicalComplex
      (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj M) ⋙
    HomologicalComplex₂.totalFunctor (ModuleCat.{u} R₀) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (ComplexShape.up ℤ)
  exact HomologicalComplex.Acyclic.of_iso (F.mapIso e) (hK M hM)

/-- **A complex that is K-flat over the base computes its own derived base change.** For `A` and
`B` Tor independent over `R` and `T` a pushout of `A ← R → B`, the comparison from derived to
termwise extension of scalars along `A → T` is invertible on every complex of `A`-modules whose
restriction to `R` is K-flat. Nothing is assumed about the complex over `A`. -/
public theorem isIso_comparison_of_kFlat_restrictScalars
    (hTor : TorIndependent R A B) (KM : CochainComplex (ModuleCat.{u} A) ℤ)
    (hKM : CochainComplex.KFlat
      (((ModuleCat.restrictScalars (algebraMap R A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj KM)) :
    IsIso ((totalDerivedExtensionScalars (algebraMap A T)).comparison.app KM) := by
  let Dbase := totalDerivedExtensionScalars.{u, u, u} (algebraMap R B)
  let Dtop := totalDerivedExtensionScalars.{u, u, u} (algebraMap A T)
  let sq : (algebraMap A T).comp (algebraMap R A) = (algebraMap B T).comp (algebraMap R B) :=
    (IsScalarTower.algebraMap_eq R A T).symm.trans (IsScalarTower.algebraMap_eq R B T)
  let cmp := @derivedBaseChangeComparison.{u, u, u, u, u, u + 1, u + 1, u + 1, u + 1}
    R A B T _ _ _ _ _ _ _ _
    (algebraMap R A) (algebraMap R B) (algebraMap A T) (algebraMap B T)
    sq Dbase.functor Dtop.functor Dbase.comparison Dtop.comparison
    Dbase.isLeftDerived Dtop.isLeftDerived
  have hcmp : IsIso cmp.2.1 :=
    @derivedBaseChangeComparison_isIso_of_torIndependent.{u, u, u, u, u, u + 1, u + 1, u + 1,
        u + 1}
      R A B T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hTor Dbase.functor Dtop.functor Dbase.comparison Dtop.comparison
      Dbase.isLeftDerived Dtop.isLeftDerived
  have hunderived : ∀ N : ModuleCat.{u} A, IsIso (cmp.1.app N) := by
    intro N
    rw [ConcreteCategory.isIso_iff_bijective]
    let : Module R N := Module.compHom N (algebraMap R A)
    let : IsScalarTower R A N := ⟨fun r a m => by
      rw [Algebra.smul_def]
      change ((algebraMap R A r) * a) • m = (algebraMap R A r) • a • m
      exact mul_smul _ _ _⟩
    let eB : (ModuleCat.restrictScalars (algebraMap R B)).obj (ModuleCat.of B B) ≃ₗ[R] B :=
      { AddEquiv.refl B with
        map_smul' := fun r b => (Algebra.smul_def (R := R) (A := B) r b).symm }
    let eT : (ModuleCat.restrictScalars (algebraMap A T)).obj (ModuleCat.of T T) ≃ₗ[A] T :=
      { AddEquiv.refl T with
        map_smul' := fun a x => (Algebra.smul_def (R := A) (A := T) a x).symm }
    let eA := eT.trans (Algebra.IsPushout.equiv R A B T).symm.toLinearEquiv
    let v := TensorProduct.congr eB (LinearEquiv.refl R N)
    let w := TensorProduct.congr eA (LinearEquiv.refl A N)
    let ψ := w.toAddEquiv.toAddMonoidHom.comp
      ((cmp.1.app N).hom.toAddMonoidHom.comp v.symm.toAddEquiv.toAddMonoidHom)
    have hψ : Function.Bijective ψ := by
      apply bijective_tensorProduct_baseChange
      intro b m
      change w (cmp.1.app N (v.symm (b ⊗ₜ[R] m))) = ((1 : A) ⊗ₜ[R] b) ⊗ₜ[A] m
      change w (cmp.1.app N (b ⊗ₜ[R,algebraMap R B] m)) = _
      rw [cmp.2.2.1]
      change (Algebra.IsPushout.equiv R A B T).symm (algebraMap B T b) ⊗ₜ[A] m = _
      rw [Algebra.IsPushout.equiv_symm_algebraMap_right]
    exact (v.symm.bijective.of_comp_iff _).mp ((w.bijective.of_comp_iff' _).mp hψ)
  have hcmp1 : IsIso cmp.1 := NatIso.isIso_of_isIso_app cmp.1
  have hbase : IsIso (Dbase.comparison.app
      (((ModuleCat.restrictScalars (algebraMap R A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj KM)) :=
    Dbase.comparison_isIso_of_kFlat _ hKM
  have hnat : IsIso ((NatTrans.mapHomologicalComplex cmp.1 (ComplexShape.up ℤ)).app KM) :=
    inferInstanceAs
      (IsIso ((NatIso.mapHomologicalComplex (asIso cmp.1) (ComplexShape.up ℤ)).hom.app KM))
  have heq := @derivedBaseChangeComparison_snd_app_comp_counit.{u, u, u, u, u, u + 1, u + 1,
      u + 1, u + 1}
    R A B T _ _ _ _ _ _ _ _
    (algebraMap R A) (algebraMap R B) (algebraMap A T) (algebraMap B T)
    sq Dbase.functor Dtop.functor Dbase.comparison Dtop.comparison
    Dbase.isLeftDerived Dtop.isLeftDerived KM
  have hfactR : IsIso ((ModuleCat.restrictScalars
      (algebraMap R A)).mapDerivedCategoryFactors.hom.app KM) :=
    inferInstanceAs (IsIso (((ModuleCat.restrictScalars
      (algebraMap R A)).mapDerivedCategoryFactors.app KM).hom))
  have hfactT : IsIso ((ModuleCat.restrictScalars
      (algebraMap B T)).mapDerivedCategoryFactors.hom.app
      (((ModuleCat.extendScalars (algebraMap A T)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj KM)) :=
    inferInstanceAs (IsIso (((ModuleCat.restrictScalars
      (algebraMap B T)).mapDerivedCategoryFactors.app
      (((ModuleCat.extendScalars (algebraMap A T)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj KM)).hom))
  have hcmpapp : IsIso (cmp.2.1.app (DerivedCategory.Q.obj KM)) := inferInstance
  have h1 : IsIso (Dbase.functor.map ((ModuleCat.restrictScalars
      (algebraMap R A)).mapDerivedCategoryFactors.hom.app KM)) := inferInstance
  have h3 : IsIso (DerivedCategory.Q.map
      ((NatTrans.mapHomologicalComplex cmp.1 (ComplexShape.up ℤ)).app KM)) := inferInstance
  have hmap : IsIso ((ModuleCat.restrictScalars (algebraMap B T)).mapDerivedCategory.map
      (Dtop.comparison.app KM)) :=
    isIso_mid_of_eq heq hcmpapp hfactT (IsIso.comp_isIso' h1 (IsIso.comp_isIso' hbase h3))
  exact isIso_of_reflects_iso (Dtop.comparison.app KM)
    (ModuleCat.restrictScalars (algebraMap B T)).mapDerivedCategory

/-- **A module flat over the base computes its own derived base change.** For `A` and `B` Tor
independent over `R` and `T` a pushout of `A ← R → B`, the comparison from derived to termwise
extension of scalars along `A → T` is invertible on the single complex of an `A`-module whose
restriction to `R` is flat. -/
@[sga "3 VIB 12.7" "more general"]
public theorem isIso_comparison_single_of_flat
    (hTor : TorIndependent R A B) (M : ModuleCat.{u} A)
    (hM : Module.Flat R ((ModuleCat.restrictScalars (algebraMap R A)).obj M)) :
    IsIso ((totalDerivedExtensionScalars (algebraMap A T)).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj M)) := by
  refine isIso_comparison_of_kFlat_restrictScalars (T := T) hTor _
    (kFlat_of_iso
      ((HomologicalComplex.singleMapHomologicalComplex
        (ModuleCat.restrictScalars (algebraMap R A)) (ComplexShape.up ℤ) 0).app M).symm
      (single_kFlat_of_flat _ hM))

end RingTheory.TorIndependence

end
