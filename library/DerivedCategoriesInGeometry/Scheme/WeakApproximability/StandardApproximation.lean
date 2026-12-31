/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.WeakApproximability.ModuleDerivedCategory
public import DerivedCategoriesInGeometry.Scheme.WeakApproximability.StandardAisleGeneration
public import Preliminaries.DerivedCategories.StupidTruncationLE
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FlatResolution
public import TriangulatedCategories.WeakApproximability.CoprodOfComplexes

/-!
# Approximation triangles in `D(A)` for the standard `t`-structure

For a commutative ring `A`, every object `F` of the aisle `D^{≤ 0}` of the standard `t`-structure
of `D(A)` sits in a distinguished triangle `E → F → D → E[1]` with `E` in the envelope
`⟨A⟩^{[-1, 1]}` of the regular module and `D` in `D^{≤ -1}`: represent `F` by a complex `P` of
projective modules strictly in degrees `≤ 0` (AxiomMath's
`DCAG.TorAmplitude.exists_projective_representative_of_isLE`) and split off its
degree-zero term by the stupid truncation `P⁰[0] → σ^{≤0} P → σ^{≤-1} P` (AxiomMath's
`DCAG.StupidTruncation.stupidTruncLEShortComplex_shortExact`, StacksFrontier,
`Algebra/Homology/StupidTruncationLE.lean`), where `σ^{≤0} P ≅ P`.  This is the
approximation-triangle field of weak approximation data for `D(A)` with generator `A[0]` and
bound one.

## Main results

* `DCAG.WeakApproximability.Affine.envelope_Q_single_zero_of_projective`: projective modules
  in degree zero lie in the envelope `⟨A⟩^{[0, 0]}`.
* `DCAG.WeakApproximability.Affine.exists_approximation_triangle`.

## Implementation notes

The statement holds at every model of `D(ModuleCat.{u} A)` with morphisms in `Type u`, the
universe of the coproducts of the envelope (see
`library/DerivedCategoriesInGeometry/Scheme/WeakApproximability/ModuleDerivedCategory.lean`).
-/

public section

namespace DCAG.WeakApproximability.Affine

open CategoryTheory Limits Pretriangulated

universe u

variable (A : Type u) [CommRing A] [HasDerivedCategory.{u} (ModuleCat.{u} A)]

/-- A projective module in degree zero lies in the envelope `⟨A⟩^{[0, 0]}` of the regular
module, being a retract of a free module. -/
theorem envelope_Q_single_zero_of_projective (M : ModuleCat.{u} A) [Projective M] :
    envelope.{u} ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))
      0 0 (DerivedCategory.Q.obj
        ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).obj M)) := by
  obtain ⟨s, hs⟩ := Module.projective_def.mp (inferInstance : Module.Projective A M)
  let r : Retract M ((ModuleCat.free A).obj M) :=
    { i := ModuleCat.ofHom s
      r := ModuleCat.ofHom (Finsupp.linearCombination A _root_.id)
      retract := by
        apply ModuleCat.hom_ext
        exact LinearMap.ext hs }
  rw [envelope_eq_retractClosure]
  refine ObjectProperty.prop_retractClosure
    (coprod_Q_single_free A (.of_mem _ (shiftInterval_iff.mpr ⟨0, by lia, by lia, ⟨?_⟩⟩)) M)
    (r.map (CochainComplex.singleFunctor (ModuleCat.{u} A) 0 ⋙ DerivedCategory.Q))
  exact (((DerivedCategory.singleFunctors (ModuleCat.{u} A)).shiftIso
    0 0 0 (by lia)).app (ModuleCat.of A A)).symm

/-- **Approximation triangles in `D(A)`**: every `F ∈ D^{≤ 0}` admits a distinguished triangle
`E → F → D → E[1]` with `E` in the envelope `⟨A⟩^{[-1, 1]}` of the regular module and
`D ∈ D^{≤ -1}`. -/
theorem exists_approximation_triangle (F : DerivedCategory (ModuleCat.{u} A))
    (hF : DerivedCategory.TStructure.t.le 0 F) :
    ∃ (E D : DerivedCategory (ModuleCat.{u} A)) (f : E ⟶ F) (g : F ⟶ D) (h : D ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang (DerivedCategory (ModuleCat.{u} A)) ∧
      envelope.{u} ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))
        (-1) 1 E ∧
      DerivedCategory.TStructure.t.le (-1) D := by
  have : F.IsLE 0 := (DerivedCategory.TStructure.t.le_iff_isLE F 0).mp hF
  obtain ⟨P, _, _, ⟨e⟩⟩ := DCAG.TorAmplitude.exists_projective_representative_of_isLE F 0
    ((DerivedCategory.isLE_iff F 0).1 this)
  have hS := DCAG.StupidTruncation.stupidTruncLEShortComplex_shortExact P 0 (-1) (by lia)
  let T := DerivedCategory.triangleOfSES hS
  have hT : T ∈ distTriang (DerivedCategory (ModuleCat.{u} A)) :=
    DerivedCategory.triangleOfSES_distinguished hS
  let e' : T.obj₂ ≅ F := (DerivedCategory.Q.mapIso
    (asIso (P.πStupidTrunc (ComplexShape.embeddingUpIntLE 0)))).symm ≪≫ e.symm
  have hD : DerivedCategory.TStructure.t.le (-1) T.obj₃ :=
    ⟨P.stupidTrunc (ComplexShape.embeddingUpIntLE (-1)), Iso.refl _, inferInstance⟩
  refine ⟨T.obj₁, T.obj₃, T.mor₁ ≫ e'.hom, e'.inv ≫ T.mor₂, T.mor₃, ?_,
    envelope_mono _ (by lia) (by lia) _ (envelope_Q_single_zero_of_projective A (P.X 0)), hD⟩
  refine isomorphic_distinguished T hT _ (Triangle.isoMk _ _ (Iso.refl _) e'.symm (Iso.refl _)
    ?_ ?_ ?_) <;> simp

end DCAG.WeakApproximability.Affine
