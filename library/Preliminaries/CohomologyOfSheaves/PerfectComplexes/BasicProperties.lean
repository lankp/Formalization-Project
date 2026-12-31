/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/BasicProperties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
import Preliminaries.Tags.StacksAttribute

/-!
# Perfect complexes on a ringed space and their basic properties

A complex of `𝒪_X`-modules on a ringed space `X` is perfect if it is locally quasi-isomorphic to a
strictly perfect complex. An object of the derived category is perfect if a perfect complex
represents it.

## Main definitions

* `AlgebraicGeometry.RingedSpace.IsPerfectComplex`: perfect complexes of modules.
* `AlgebraicGeometry.RingedSpace.IsPerfect`: perfect objects of the derived category.

## Main results

* `AlgebraicGeometry.RingedSpace.isPerfectComplex_of_isStrictlyPerfect`: a strictly perfect complex
  is perfect.
* `AlgebraicGeometry.RingedSpace.IsPerfect.isPseudoCoherent`: a perfect object is pseudo-coherent.

## References

* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.RingedSpace

universe u d

variable {X : RingedSpace.{u, u}}

/-- A complex of `𝒪_X`-modules is perfect if on the members of an open cover there are
quasi-isomorphisms from strictly perfect complexes to its restrictions. -/
public def IsPerfectComplex (E : CochainComplex (StrictlyPerfect.OXMod.{u, u} X) ℤ) : Prop :=
  ∃ (I : Type u) (U : I → Opens X.carrier), iSup U = ⊤ ∧
    ∀ i : I, ∃ P : CochainComplex
        (StrictlyPerfect.OXMod.{u, u} (X.restrict (U i).isOpenEmbedding)) ℤ,
      StrictlyPerfect.IsStrictlyPerfect P ∧
        ∃ f : P ⟶ restrictComplex E (U i), QuasiIso f

/-- The definition of a perfect complex. -/
public theorem isPerfectComplex_iff (E : CochainComplex (StrictlyPerfect.OXMod.{u, u} X) ℤ) :
    IsPerfectComplex E ↔
      ∃ (I : Type u) (U : I → Opens X.carrier), iSup U = ⊤ ∧
        ∀ i : I, ∃ P : CochainComplex
            (StrictlyPerfect.OXMod.{u, u} (X.restrict (U i).isOpenEmbedding)) ℤ,
          StrictlyPerfect.IsStrictlyPerfect P ∧
            ∃ f : P ⟶ restrictComplex E (U i), QuasiIso f :=
  Iff.rfl

/-- An object of the derived category is perfect if a perfect complex represents it. -/
public def IsPerfect [HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u} X)]
    (K : DerivedCategory (StrictlyPerfect.OXMod.{u, u} X)) : Prop :=
  ∃ E : CochainComplex (StrictlyPerfect.OXMod.{u, u} X) ℤ,
    IsPerfectComplex E ∧ Nonempty (DerivedCategory.Q.obj E ≅ K)

end AlgebraicGeometry.RingedSpace

end

/-! ### Basic properties of perfect complexes -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.RingedSpace

universe u d

variable {X : RingedSpace.{u, u}}

/-- A strictly perfect complex of `𝒪_X`-modules is perfect. -/
public theorem isPerfectComplex_of_isStrictlyPerfect
    {E : CochainComplex (StrictlyPerfect.OXMod.{u, u} X) ℤ}
    (h : StrictlyPerfect.IsStrictlyPerfect E) : IsPerfectComplex E :=
  ⟨PUnit.{u + 1}, fun _ ↦ ⊤, iSup_const, fun _ ↦
    ⟨restrictComplex E ⊤, isStrictlyPerfect_restrictComplex h ⊤, 𝟙 _, inferInstance⟩⟩

/-- A complex isomorphic to a perfect complex is perfect. -/
public theorem IsPerfectComplex.of_iso
    {E E' : CochainComplex (StrictlyPerfect.OXMod.{u, u} X) ℤ}
    (h : IsPerfectComplex E) (e : E ≅ E') : IsPerfectComplex E' := by
  obtain ⟨I, U, hU, hcov⟩ := h
  refine ⟨I, U, hU, fun i ↦ ?_⟩
  obtain ⟨P, hP, α, hα⟩ := hcov i
  have hiso : restrictComplex E (U i) ≅ restrictComplex E' (U i) :=
    ((restrictModules X (U i)).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso e
  exact ⟨P, hP, α ≫ hiso.hom, inferInstance⟩

/-- A perfect complex represents a perfect object of the derived category. -/
public theorem IsPerfectComplex.isPerfect
    [HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u} X)]
    {E : CochainComplex (StrictlyPerfect.OXMod.{u, u} X) ℤ} (h : IsPerfectComplex E) :
    IsPerfect (DerivedCategory.Q.obj E) :=
  ⟨E, h, ⟨Iso.refl _⟩⟩

/-- A strictly perfect complex represents a perfect object of the derived category. -/
public theorem isPerfect_Q_obj_of_isStrictlyPerfect
    [HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u} X)]
    {P : CochainComplex (StrictlyPerfect.OXMod.{u, u} X) ℤ}
    (h : StrictlyPerfect.IsStrictlyPerfect P) : IsPerfect (DerivedCategory.Q.obj P) :=
  (isPerfectComplex_of_isStrictlyPerfect h).isPerfect

/-- An object isomorphic to a perfect object is perfect. -/
public theorem IsPerfect.of_iso [HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u} X)]
    {K K' : DerivedCategory (StrictlyPerfect.OXMod.{u, u} X)} (h : IsPerfect K) (e : K ≅ K') :
    IsPerfect K' := by
  obtain ⟨E, hE, ⟨f⟩⟩ := h
  exact ⟨E, hE, ⟨f.trans e⟩⟩

open scoped ZeroObject in
/-- A zero object of the derived category is perfect. -/
public theorem isPerfect_of_isZero [HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u} X)]
    {K : DerivedCategory (StrictlyPerfect.OXMod.{u, u} X)} (h : Limits.IsZero K) :
    IsPerfect K :=
  (isPerfect_Q_obj_of_isStrictlyPerfect (X := X)
    (StrictlyPerfect.isStrictlyPerfect_of_forall_isZero fun i ↦
      (HomologicalComplex.eval _ _ i).map_isZero (Limits.isZero_zero _))).of_iso
    ((DerivedCategory.Q.map_isZero (Limits.isZero_zero _)).iso h)

/-- A perfect complex is pseudo-coherent. -/
public theorem IsPerfectComplex.isPseudoCoherentComplex
    {E : CochainComplex (StrictlyPerfect.OXMod.{u, u, u} X) ℤ} (h : IsPerfectComplex E) :
    IsPseudoCoherentComplex E := by
  obtain ⟨I, U, hU, hcov⟩ := h
  intro m x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hU ▸ trivial : x ∈ iSup U)
  obtain ⟨P, hP, α, hα⟩ := hcov i
  exact ⟨U i, hi, P, hP, α, fun _ _ ↦ inferInstance, inferInstance⟩

/-- A perfect object is pseudo-coherent. -/
public theorem IsPerfect.isPseudoCoherent
    [HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u, u} X)]
    {K : DerivedCategory (StrictlyPerfect.OXMod.{u, u, u} X)} (h : IsPerfect K) :
    IsPseudoCoherent K := by
  obtain ⟨E, hE, hiso⟩ := h
  exact ⟨E, hE.isPseudoCoherentComplex, hiso⟩

end AlgebraicGeometry.RingedSpace

end
