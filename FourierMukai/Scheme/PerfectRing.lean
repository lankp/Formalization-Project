/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.WeakApproximability.Basic
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Triangulated.Generators
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Perfect complexes for a ring

`Perf A` for a commutative ring `A` is the thick triangulated envelope of the ring object `A`
in `D(A-Mod)`; `Db A` are the bounded complexes.  Proved: `Perf A` contains `A`, is triangulated
and closed under shifts and cones, and `Perf A ≤ Db A`; `Db A` is triangulated and closed under
retracts.

Perfect ⇒ compact is in `Scheme/PerfectCompactThick.lean`; compact ⇒ perfect, from Stacks 09SR,
in the small-Hom model is in `Scheme/Neeman32Inputs.lean`.
-/

@[expose] public section

namespace RelativeFM

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated
open RelativeWeakApprox
open scoped ZeroObject

universe w v u

namespace DerivedCohomology

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The bounded part of the canonical `t`-structure is closed under retracts.
Mathlib records its triangulated closure but does not yet package this thickness
instance globally. -/
lemma bounded_of_retract {X Y : DerivedCategory C} (r : Retract X Y)
    (hY : DerivedCategory.TStructure.t.bounded Y) :
    DerivedCategory.TStructure.t.bounded X := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hY
  constructor
  · refine ⟨a, (DerivedCategory.isGE_iff X a).2 fun i hi => ?_⟩
    exact IsZero.of_mono ((DerivedCategory.homologyFunctor C i).map r.i)
      ((DerivedCategory.isGE_iff Y a).1 ha i hi)
  · refine ⟨b, (DerivedCategory.isLE_iff X b).2 fun i hi => ?_⟩
    exact IsZero.of_mono ((DerivedCategory.homologyFunctor C i).map r.i)
      ((DerivedCategory.isLE_iff Y b).1 hb i hi)

end DerivedCohomology

section RingPerfect

variable (A : Type u) [CommRing A]

attribute [local instance] HasDerivedCategory.standard

/-- The regular module, regarded as a complex concentrated in degree zero. -/
noncomputable def ringObject : DerivedCategory (ModuleCat A) :=
  (DerivedCategory.singleFunctor (ModuleCat A) 0).obj (ModuleCat.of A A)

/-- `D^b(A)` as an object property, rather than as a bundled full
subcategory.  This makes it directly comparable with `Perf A`. -/
def Db : ObjectProperty (DerivedCategory (ModuleCat A)) :=
  DerivedCategory.TStructure.t.bounded

/-- `D^b(A)` is triangulated. -/
instance db_isTriangulated : (Db A).IsTriangulated := by
  unfold Db
  infer_instance

/-- `D^b(A)` is closed under retracts. -/
instance db_isStableUnderRetracts : (Db A).IsStableUnderRetracts where
  of_retract := DerivedCohomology.bounded_of_retract

/-- **GL26, Section 2.2 (affine case).** `Perf(A)` is the smallest triangulated,
retract-closed object property containing `A[0]`.  Mathlib's
`triangEnvelope` includes shifts, finite binary sums, mapping cones and
retracts. -/
noncomputable def Perf : ObjectProperty (DerivedCategory (ModuleCat A)) :=
  (ObjectProperty.singleton (ringObject A)).triangEnvelope

/-- The defining generator is perfect. -/
theorem ringObject_mem_perf : Perf A (ringObject A) := by
  apply ObjectProperty.le_triangEnvelope
  exact ObjectProperty.ofObj_apply _ Unit.unit

/-- `Perf(A)` is a triangulated subcategory. -/
instance perf_isTriangulated : (Perf A).IsTriangulated := by
  unfold Perf
  infer_instance

/-- Closure of perfect complexes under integer shifts. -/
theorem perf_shift {X : DerivedCategory (ModuleCat A)} (hX : Perf A X) (n : ℤ) :
    Perf A (X⟦n⟧) :=
  (Perf A).le_shift n X hX

/-- Mapping cones of morphisms between perfect complexes can be chosen perfect.
This is the cone form of `perf_isTriangulated`. -/
theorem perf_exists_cone {X Y : DerivedCategory (ModuleCat A)}
    (f : X ⟶ Y) (hX : Perf A X) (hY : Perf A Y) :
    ∃ (Z : DerivedCategory (ModuleCat A)) (_ : Perf A Z) (g : Y ⟶ Z)
      (h : Z ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang _ :=
  (Perf A).distinguished_cocone_triangle f hX hY

/-- Every perfect complex is cohomologically bounded. -/
theorem perf_le_db : Perf A ≤ Db A := by
  rw [Perf, ObjectProperty.triangEnvelope_le_iff, ObjectProperty.singleton_le_iff]
  unfold ringObject
  exact ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩

end RingPerfect

end RelativeFM
