/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/MorphismProperty/FaithfullyFlatRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.RingTheory.Finiteness.Descent
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.FaithfullyFlatModel
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlatComp

/-!
# Descent of finiteness along a faithfully flat ring map

Let `R → A → B` be ring maps, with `A → B` faithfully flat and of finite presentation.  If `R → B`
is of finite presentation or of finite type, then so is `R → A`.

## Main results

* `RingHom.finitePresentation_of_comp_of_faithfullyFlat`: finite presentation.
* `RingHom.finiteType_of_comp_of_faithfullyFlat_of_finitePresentation`: finite type.

## References

* [Stacks Project, Tag 02KK](https://stacks.math.columbia.edu/tag/02KK)
* [Stacks Project, Tag 0367](https://stacks.math.columbia.edu/tag/0367)
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace RingHom

/-- `finitePresentation_of_comp_of_faithfullyFlat` for `A` and `B` in one universe. -/
private theorem finitePresentation_of_comp_of_faithfullyFlat_sameUniverse
    {R : Type u} {A B : Type v} [CommRing R] [CommRing A] [CommRing B]
    (f : R →+* A) (g : A →+* B) (hcomp : (g.comp f).FinitePresentation)
    (hff : g.FaithfullyFlat) (hfp : g.FinitePresentation) : f.FinitePresentation := by
  algebraize [f, g, g.comp f]
  obtain ⟨A₀, B₀, _, _, _, _, _, _, _, _, _, _, _, _, _, hpush⟩ :=
    Algebra.exists_faithfullyFlat_finitePresentation_model (R := R) (A := A) (B := B)
  let _ : Algebra R B₀ := ((algebraMap A₀ B₀).comp (algebraMap R A₀)).toAlgebra
  have : IsScalarTower R A₀ B₀ := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R B₀ B := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R A B, IsScalarTower.algebraMap_apply R A₀ A,
      IsScalarTower.algebraMap_apply R A₀ B₀, ← IsScalarTower.algebraMap_apply A₀ A B,
      ← IsScalarTower.algebraMap_apply A₀ B₀ B]
  have : Algebra.FinitePresentation R B₀ := .trans R A₀ B₀
  have : Algebra.FinitePresentation B₀ B := .of_restrict_scalars_finitePresentation R B₀ B
  have : Algebra.IsPushout A₀ B₀ A B := hpush.symm
  have : Algebra.FinitePresentation B₀ (B₀ ⊗[A₀] A) :=
    .equiv (Algebra.IsPushout.equiv A₀ B₀ A B).symm
  have : Algebra.FinitePresentation A₀ A :=
    .of_finitePresentation_tensorProduct_of_faithfullyFlat B₀
  exact Algebra.FinitePresentation.trans R A₀ A

/-- If `R → B` is of finite presentation and `A → B` is faithfully flat and of finite presentation,
then `R → A` is of finite presentation. See also [EGA, IV 11.3.16], [EGA, IV 11.3.17],
[SGA, 3 V 9.1], [SGA, 3 XIX 2.1]. -/
@[stacks 02KK]
theorem finitePresentation_of_comp_of_faithfullyFlat
    {R : Type u} {A : Type v} {B : Type w} [CommRing R] [CommRing A] [CommRing B]
    (f : R →+* A) (g : A →+* B) (hcomp : (g.comp f).FinitePresentation)
    (hff : g.FaithfullyFlat) (hfp : g.FinitePresentation) : f.FinitePresentation := by
  let eA : ULift.{max v w} A ≃+* A := ULift.ringEquiv
  let eB : ULift.{max v w} B ≃+* B := ULift.ringEquiv
  let f' : R →+* ULift.{max v w} A := eA.symm.toRingHom.comp f
  let g' : ULift.{max v w} A →+* ULift.{max v w} B :=
    eB.symm.toRingHom.comp (g.comp eA.toRingHom)
  have hcomp' : (g'.comp f').FinitePresentation := by
    convert (show eB.symm.toRingHom.FinitePresentation from
      RingHom.FinitePresentation.of_bijective eB.symm.bijective).comp hcomp using 1
    ext x
    simp [g', f', RingHom.comp_apply]
  have hff' : g'.FaithfullyFlat :=
    RingHom.FaithfullyFlat.comp
      (RingHom.FaithfullyFlat.comp (RingHom.FaithfullyFlat.of_bijective eA.bijective) hff)
      (RingHom.FaithfullyFlat.of_bijective eB.symm.bijective)
  have hfp' : g'.FinitePresentation :=
    (RingHom.FinitePresentation.of_bijective eB.symm.bijective).comp
      (hfp.comp (RingHom.FinitePresentation.of_bijective eA.bijective))
  convert (show eA.toRingHom.FinitePresentation from
      RingHom.FinitePresentation.of_bijective eA.bijective).comp
    (finitePresentation_of_comp_of_faithfullyFlat_sameUniverse f' g' hcomp' hff' hfp') using 1
  ext x
  simp [f', RingHom.comp_apply]

/-- `finiteType_of_comp_of_faithfullyFlat_of_finitePresentation` for `A` and `B` in one universe. -/
private theorem finiteType_of_comp_of_faithfullyFlat_of_finitePresentation_sameUniverse
    {R : Type u} {A B : Type v} [CommRing R] [CommRing A] [CommRing B]
    {f : R →+* A} {g : A →+* B} (hgf : (g.comp f).FiniteType)
    (hflat : g.FaithfullyFlat) (hfp : g.FinitePresentation) : f.FiniteType := by
  algebraize [f, g, g.comp f]
  have : Module.FaithfullyFlat A B := RingHom.faithfullyFlat_algebraMap_iff.mp hflat
  have : Algebra.FinitePresentation A B := RingHom.finitePresentation_algebraMap.mp hfp
  have : Algebra.FiniteType R B := RingHom.finiteType_algebraMap.mp hgf
  obtain ⟨A₀, B₀, _, _, _, _, _, hRA₀A, _, _, hA₀AB, hA₀B₀B,
    hA₀, hB₀, _, hpush⟩ :=
    Algebra.exists_faithfullyFlat_finitePresentation_model (R := R) (A := A) (B := B)
  let _ : Algebra.FinitePresentation R A₀ := hA₀
  let _ : Module.FaithfullyFlat A₀ B₀ := hB₀
  let _ : Algebra R B₀ := ((algebraMap A₀ B₀).comp (algebraMap R A₀)).toAlgebra
  have : IsScalarTower R A₀ B₀ := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R A₀ B := .of_algebraMap_eq fun r ↦
    (IsScalarTower.algebraMap_apply R A B r).trans <|
      (congrArg (algebraMap A B) (IsScalarTower.algebraMap_apply R A₀ A r)).trans <|
        (IsScalarTower.algebraMap_apply A₀ A B (algebraMap R A₀ r)).symm
  have : IsScalarTower R B₀ B := .of_algebraMap_eq fun r ↦
    (IsScalarTower.algebraMap_apply R A₀ B r).trans
      (IsScalarTower.algebraMap_apply A₀ B₀ B (algebraMap R A₀ r))
  have : Algebra.FiniteType B₀ B := Algebra.FiniteType.of_restrictScalars_finiteType R B₀ B
  let _ : Algebra.IsPushout A₀ B₀ A B := Algebra.IsPushout.symm hpush
  let _ : Algebra B₀ (B₀ ⊗[A₀] A) := Algebra.TensorProduct.leftAlgebra
  have : Algebra.FiniteType B₀ (B₀ ⊗[A₀] A) :=
    Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType B₀ B))
      (Algebra.IsPushout.equiv A₀ B₀ A B).symm
  have : Algebra.FiniteType A₀ A :=
    Algebra.FiniteType.of_finiteType_tensorProduct_of_faithfullyFlat B₀
  change (algebraMap R A).FiniteType
  rw [RingHom.finiteType_algebraMap]
  exact (Algebra.FiniteType.of_finitePresentation (R := R) (A := A₀)).trans inferInstance

/-- If `R → B` is of finite type and `A → B` is faithfully flat and of finite presentation, then
`R → A` is of finite type. See also [EGA, IV 11.3.16], [EGA, IV 11.3.17], [EGA, IV 17.7.5],
[SGA, 3 V 9.1]. -/
@[stacks 0367]
theorem finiteType_of_comp_of_faithfullyFlat_of_finitePresentation
    {R : Type u} {A : Type v} {B : Type w}
    [CommRing R] [CommRing A] [CommRing B]
    {f : R →+* A} {g : A →+* B}
    (hgf : (g.comp f).FiniteType) (hflat : g.FaithfullyFlat)
    (hfp : g.FinitePresentation) :
    f.FiniteType := by
  let eA : ULift.{max v w} A ≃+* A := ULift.ringEquiv
  let eB : ULift.{max v w} B ≃+* B := ULift.ringEquiv
  let f' : R →+* ULift.{max v w} A := eA.symm.toRingHom.comp f
  let g' : ULift.{max v w} A →+* ULift.{max v w} B :=
    eB.symm.toRingHom.comp (g.comp eA.toRingHom)
  have hgf' : (g'.comp f').FiniteType := by
    convert (RingHom.FiniteType.of_surjective eB.symm.toRingHom eB.symm.surjective).comp hgf
      using 1
    ext
    simp [f', g', eA, eB]
  have hflat' : g'.FaithfullyFlat :=
    RingHom.FaithfullyFlat.comp
      (RingHom.FaithfullyFlat.comp (RingHom.FaithfullyFlat.of_bijective eA.bijective) hflat)
      (RingHom.FaithfullyFlat.of_bijective eB.symm.bijective)
  have hfp' : g'.FinitePresentation :=
    (RingHom.FinitePresentation.of_bijective eB.symm.bijective).comp
      (hfp.comp (RingHom.FinitePresentation.of_bijective eA.bijective))
  convert (RingHom.FiniteType.of_surjective eA.toRingHom eA.surjective).comp
    (finiteType_of_comp_of_faithfullyFlat_of_finitePresentation_sameUniverse hgf' hflat' hfp')
    using 1
  ext
  simp [f', eA]

end RingHom
