/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/Gorenstein.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.CommutativeAlgebra.RegularRing.Defs
public import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension
public import Preliminaries.MoreOnAlgebra.Dualizing.FiniteMapDualizing
public import Preliminaries.MoreOnAlgebra.Homology.InjectiveDimension.Noetherian
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveHomologySplitting

/-!
# Gorenstein rings

A Noetherian local ring is Gorenstein if it is a dualizing complex over itself.  This is a condition
on the injective dimension only: the ring `A` is its own derived endomorphism ring.

## Main definitions

* `Dualizing.IsGorensteinLocalRing`: Gorenstein local rings.
* `Dualizing.IsGorensteinRing`: Gorenstein rings.

## Main results

* `Dualizing.isDerivedHomothetyQuasiIso_ring`: `A → RHom_A(A, A)` is an isomorphism.
* `Dualizing.IsRegularLocalRing.isGorensteinLocalRing`: a regular local ring is Gorenstein.
* `Dualizing.IsRegularRing.isGorensteinRing`: a regular ring is Gorenstein.
* `Dualizing.isGorensteinLocalRing_iff_residueField_ext_vanishing`: `A` is Gorenstein if and only if
  `Ext^i(κ, A) = 0` for large `i`.

## References

* [Stacks Project, Tag 0AWX](https://stacks.math.columbia.edu/tag/0AWX)
* [Stacks Project, Tag 0BJI](https://stacks.math.columbia.edu/tag/0BJI)
* [Stacks Project, Tag 0DW7](https://stacks.math.columbia.edu/tag/0DW7)
-/

@[expose] public section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- A Noetherian local ring is Gorenstein if it is a dualizing complex over itself, in degree zero.
It is an abbreviation, since it is a case of `IsDualizingComplex`. -/
@[stacks 0DW7 "(1)"]
abbrev IsGorensteinLocalRing (A : Type u) [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] : Prop :=
  Dualizing.IsDualizingComplex
    ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))

/-- A Noetherian ring is Gorenstein if its local rings are.  It is an abbreviation, since it is a
statement on `IsGorensteinLocalRing`. -/
@[stacks 0DW7 "(2)"]
abbrev IsGorensteinRing (A : Type u) [CommRing A] [IsNoetherianRing A] : Prop :=
  ∀ (p : Ideal A) [p.IsPrime], IsGorensteinLocalRing (Localization.AtPrime p)

/-- The ring `A` as an object of its derived category.  It is an abbreviation, since it is a value
of a functor of Mathlib. -/
private noncomputable abbrev ringObj (A : Type u) [CommRing A] :
    DerivedCategory (ModuleCat.{u} A) :=
  (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)

/-- A free module of rank one is projective. -/
private instance projective_ring (A : Type u) [CommRing A] : Projective (ModuleCat.of A A) :=
  ModuleCat.projective_of_free (Module.Basis.singleton Unit A)

/-- The cohomology of `A` is zero outside degree zero. -/
private theorem isZero_homology_ringObj (A : Type u) [CommRing A] {n : ℤ} (hn : n ≠ 0) :
    Limits.IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj (ringObj A)) :=
  DerivedCategory.Plus.isZero_homologyFunctor_singleFunctor_obj (ModuleCat.of A A) hn

/-- The morphisms from `A` to an object `X` of the derived category are `H⁰(X)`. -/
private noncomputable def homRingEquiv {A : Type u} [CommRing A]
    (X : DerivedCategory (ModuleCat.{u} A)) :
    (ringObj A ⟶ X) ≃ₗ[A] (DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj X :=
  DerivedCategory.homologyFromSingleLinearEquiv _ X 0 A ≪≫ₗ ModuleCat.homLinearEquiv ≪≫ₗ
    LinearMap.ringLmapEquivSelf A A _

/-- The map `A → RHom_A(A, A)` is an isomorphism in the derived category. -/
theorem isDerivedHomothetyQuasiIso_ring (A : Type u) [CommRing A] :
    IsDerivedHomothetyQuasiIso ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
      (ModuleCat.of A A)) := by
  refine isDerivedHomothetyQuasiIso_of_end (End.linearEquiv ≪≫ₗ homRingEquiv (ringObj A) ≪≫ₗ
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).toLinearEquiv) fun n hn ↦ ?_
  have h : Limits.IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj
      ((shiftFunctor _ n).obj (ringObj A))) :=
    (isZero_homology_ringObj A hn).of_iso
      (((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).shiftIso n 0 n (by simp)).app _)
  have := ModuleCat.subsingleton_of_isZero h
  exact (homRingEquiv _).toEquiv.subsingleton

/-- The cohomology of `A` in the derived category is finite. -/
private theorem finite_homology_ring (A : Type u) [CommRing A] (i : ℤ) : Module.Finite A
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj (ringObj A)) := by
  by_cases hi : i = 0
  · subst hi
    have : Module.Finite A ((𝟭 (ModuleCat.{u} A)).obj (ModuleCat.of A A)) := Module.Finite.self A
    exact .equiv ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app
      (ModuleCat.of A A)).symm.toLinearEquiv
  · have := ModuleCat.subsingleton_of_isZero (isZero_homology_ringObj A hi)
    infer_instance

/-- A regular local ring has finite injective dimension as a module. -/
private theorem exists_hasInjectiveDimensionLE (A : Type u) [CommRing A] [IsRegularLocalRing A] :
    ∃ n : ℕ, HasInjectiveDimensionLE (ModuleCat.of A A) n := by
  let d := (IsLocalRing.maximalIdeal A).spanFinrank
  have hd : (⨆ M : ModuleCat.{u} A, projectiveDimension M) = (d : WithBot ℕ∞) :=
    ((isRegularRing_tfae (R := A) d).out 1 2).2 <|
      show IsRegularRing A ∧ ringKrullDim A = d from
        ⟨((IsLocalRing.isRegularRing_tfae (R := A)).out 1 3).1 ‹IsRegularLocalRing A›,
        (IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).symm⟩
  refine ⟨d, ModuleCat.hasInjectiveDimensionLE_of_quotients (ModuleCat.of A A) d fun I ↦ ?_⟩
  let M : ModuleCat.{u} A := ModuleCat.of A (Shrink.{u, u} (A ⧸ I))
  have : HasProjectiveDimensionLT M (d + 1) := projectiveDimension_lt_iff.1 <|
    (ENat.WithBot.lt_add_one_iff (n := projectiveDimension M) (m := d)).2
      (hd ▸ le_iSup (fun N : ModuleCat.{u} A ↦ projectiveDimension N) M)
  exact HasProjectiveDimensionLT.subsingleton M (d + 1) (d + 1) le_rfl (ModuleCat.of A A)

/-- A module of finite injective dimension has finite injective dimension in the derived
category. -/
private theorem hasFiniteInjectiveDimension_singleFunctor {A : Type u} [CommRing A]
    {M : ModuleCat.{u} A} {n : ℕ} (hM : HasInjectiveDimensionLE M n) :
    DCAG.InjectiveDimension.HasFiniteInjectiveDimension
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M) := by
  refine (DCAG.InjectiveDimension.hasFiniteInjectiveDimension_of_bounded _).2
    ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj M)
    ⟨((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} A) 0).app M).symm⟩
    ⟨0, 0, inferInstance, inferInstance⟩ fun i ↦ ?_
  by_cases hi : i = 0
  · subst hi
    exact ⟨n, hM⟩
  · have := (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M i hi).hasInjectiveDimensionLT_zero
    exact ⟨0, hasInjectiveDimensionLT_of_ge _ 0 1 (by lia)⟩

/-- A regular local ring is Gorenstein. -/
@[stacks 0AWX "regular local rings"]
theorem IsRegularLocalRing.isGorensteinLocalRing (A : Type u) [CommRing A]
    [IsRegularLocalRing A] : IsGorensteinLocalRing A where
  finiteInjectiveDimension :=
    let ⟨_, h⟩ := exists_hasInjectiveDimensionLE A
    hasFiniteInjectiveDimension_singleFunctor h
  finiteCohomology := finite_homology_ring A
  homothetyQuasiIso := isDerivedHomothetyQuasiIso_ring A

/-- A regular ring is Gorenstein. -/
@[stacks 0AWX "regular rings"]
theorem IsRegularRing.isGorensteinRing (A : Type u) [CommRing A]
    [IsRegularRing A] : IsGorensteinRing A := by
  intro p hp
  have := IsRegularRing.isRegularLocalRing_of_isLocalization p (Localization.AtPrime p)
  exact IsRegularLocalRing.isGorensteinLocalRing (Localization.AtPrime p)

/-- A Noetherian local ring `A` with residue field `κ` is Gorenstein if and only if
`Ext^i(κ, A) = 0` for large `i`. -/
@[stacks 0BJI]
theorem isGorensteinLocalRing_iff_residueField_ext_vanishing
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A] :
    IsGorensteinLocalRing A ↔
      ∃ b : ℤ, ∀ i : ℤ, b < i →
        Subsingleton
          (DerivedCategory.Ext
            ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
              (ModuleCat.of A (Shrink.{u} (A ⧸ IsLocalRing.maximalIdeal A))))
            ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) i) := by
  have h := DCAG.InjectiveDimension.hasFiniteInjectiveDimension_iff_residueField_ext_vanishing
    ((DerivedCategory.Plus.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))
    (finite_homology_ring A)
  exact ⟨fun hA ↦ h.1 hA.finiteInjectiveDimension, fun hA ↦
    ⟨h.2 hA, finite_homology_ring A, isDerivedHomothetyQuasiIso_ring A⟩⟩

end Dualizing
