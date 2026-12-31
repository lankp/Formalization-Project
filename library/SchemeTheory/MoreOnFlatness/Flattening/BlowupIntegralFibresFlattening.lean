/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/BlowupIntegralFibresFlattening.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkFinitePresentation
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientSystem
public import SchemeTheory.Divisors.AdmissibleDominating
public import SchemeTheory.Divisors.AlgebraicGeometry.StrictTransform.Basic
public import SchemeTheory.LocalCohomology.LowDegree
public import SchemeTheory.LocalCohomology.UniformCohomologyBound
public import SchemeTheory.MoreOnMorphisms.FiberRank.FlatFibreFiniteFree
public import SchemeTheory.MorphismsOfSchemes.QuasiSeparated.LocalizedRestriction
public import SchemeTheory.PropertiesOfSchemes.Stalk

/-!
# Generic points of geometrically integral fibres

## Main results

* `AlgebraicGeometry.exists_fibre_dense_preimage`: over every point of the target of a morphism with
  geometrically integral fibres there is a point whose closure contains the fibre.
* `AlgebraicGeometry.flat_fibre_stalk_of_fibre_subset_closure`: the restriction of a module to the
  fibre is flat at such a point.

## References

* [Stacks Project, Tag 080Q](https://stacks.math.columbia.edu/tag/080Q)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The closure of a point of a fibre contains the fibre if and only if the point is dense in the
fibre. -/
private theorem fibre_subset_closure_fiberι_iff {B T : Scheme.{u}} (g : B ⟶ T) (t : T)
    (ξ : g.fiber t) : g.base ⁻¹' {t} ⊆ closure {g.fiberι t ξ} ↔ closure {ξ} = Set.univ := by
  rw [(g.fiberι t).isEmbedding.isInducing.closure_eq_preimage_closure_image,
    Set.image_singleton, Set.eq_univ_iff_forall, ← g.range_fiberι t, Set.range_subset_iff]
  rfl

/-- Over every point of the target of a morphism with geometrically integral fibres there is a point
whose closure contains the fibre. -/
theorem exists_fibre_dense_preimage {B T : Scheme.{u}} (g : B ⟶ T) [GeometricallyIntegral g]
    (t : T) : ∃ b : B, g.base b = t ∧ g.base ⁻¹' {t} ⊆ closure {b} := by
  have : IsIntegral (g.fiber t) := inferInstance
  refine ⟨g.fiberι t (genericPoint (g.fiber t)), ?_,
    (fibre_subset_closure_fiberι_iff g t _).2 (genericPoint_spec (g.fiber t))⟩
  rw [← Set.mem_singleton_iff, ← Set.mem_preimage, ← g.range_fiberι t]
  exact ⟨_, rfl⟩

/-- A point whose closure contains its fibre is the generic point of the fibre. -/
private theorem asFiber_eq_genericPoint_of_fibre_subset_closure {B T : Scheme.{u}} (g : B ⟶ T)
    [GeometricallyIntegral g] (b : B) (hb : g.base ⁻¹' {g.base b} ⊆ closure {b}) :
    g.asFiber b = genericPoint (g.fiber (g.base b)) := by
  have : IsIntegral (g.fiber (g.base b)) := inferInstance
  exact IsGenericPoint.eq ((fibre_subset_closure_fiberι_iff g _ _).1
    (by rwa [g.fiberι_asFiber b])) (genericPoint_spec (g.fiber (g.base b)))

/-- Let the closure of `b` contain its fibre.  The restriction of a module to the fibre is flat at
`b`, because the local ring of the fibre at `b` is a field. -/
theorem flat_fibre_stalk_of_fibre_subset_closure {B T : Scheme.{u}} (g : B ⟶ T)
    [GeometricallyIntegral g] (G : B.Modules) (b : B)
    (hb : g.base ⁻¹' {g.base b} ⊆ closure {b}) :
    letI := DCAG.SheafOfModules.stalkModule
      ((Scheme.Modules.pullback (g.fiberι (g.base b))).obj G) (g.asFiber b)
    Module.Flat (ToType ((g.fiber (g.base b)).presheaf.stalk (g.asFiber b)))
      (ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        ((Scheme.Modules.pullback (g.fiberι (g.base b))).obj G).val.presheaf
          (g.asFiber b))) := by
  have : IsIntegral (g.fiber (g.base b)) := inferInstance
  rw [asFiber_eq_genericPoint_of_fibre_subset_closure g b hb]
  have : Module.Free (ToType ((g.fiber (g.base b)).presheaf.stalk
      (genericPoint (g.fiber (g.base b)))))
      (ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        ((Scheme.Modules.pullback (g.fiberι (g.base b))).obj G).val.presheaf
          (genericPoint (g.fiber (g.base b))))) := Module.Free.of_divisionRing _ _
  exact Module.Flat.of_free

end AlgebraicGeometry
