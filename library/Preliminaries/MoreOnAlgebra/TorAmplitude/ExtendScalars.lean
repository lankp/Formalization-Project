/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TorAmplitude/ExtendScalars.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FlatResolution

/-!
# Tor dimension under flat extension of scalars

Let `f : A →+* B` be a homomorphism of commutative rings which makes `B` a flat `A`-module, and
let `M` be an `A`-module of Tor dimension at most `d`. Then the `B`-module `B ⊗_A M` again has
Tor dimension at most `d`. This is Stacks 066M.

## Main results

* `DCAG.TorAmplitude.hasFlatRepresentative_extendScalars`: extension of scalars along a
  flat ring map carries a flat representative concentrated in `[a, b]` to one concentrated in
  `[a, b]`.

## References

* [Stacks Project, Tag 066M](https://stacks.math.columbia.edu/tag/066M)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace DCAG.TorAmplitude

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Extension of scalars along a flat ring map preserves finite limits, hence is exact. -/
theorem preservesFiniteLimits_extendScalars {A B : Type u} [CommRing A] [CommRing B]
    {f : A →+* B} (hf : f.Flat) :
    PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} f) :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf

/-- Extension of scalars is additive, being a functor that preserves binary products. -/
theorem additive_extendScalars {A B : Type u} [CommRing A] [CommRing B]
    {f : A →+* B} (hf : f.Flat) :
    (ModuleCat.extendScalars.{u, u, u} f).Additive :=
  have := preservesFiniteLimits_extendScalars hf
  (ModuleCat.extendScalars.{u, u, u} f).additive_of_preserves_binary_products

/-- Extension of scalars along a flat ring map carries a flat representative concentrated in
`[a, b]` to a flat representative concentrated in `[a, b]`. -/
theorem hasFlatRepresentative_extendScalars {A B : Type u} [CommRing A] [CommRing B]
    {f : A →+* B} (hf : f.Flat) (K : DerivedCategory (ModuleCat.{u} A)) (a b : ℤ)
    (hK : HasFlatRepresentative.{u, u} K a b) :
    have := preservesFiniteLimits_extendScalars hf
    have := additive_extendScalars hf
    HasFlatRepresentative.{u, u}
      ((ModuleCat.extendScalars.{u, u, u} f).mapDerivedCategory.obj K) a b := by
  have := preservesFiniteLimits_extendScalars hf
  have := additive_extendScalars hf
  obtain ⟨E, hflat, hGE, hLE, ⟨e⟩⟩ := hK
  let F := ModuleCat.extendScalars.{u, u, u} f
  refine ⟨(F.mapHomologicalComplex (ComplexShape.up ℤ)).obj E, ?_, ?_, ?_, ?_⟩
  · intro n
    let : Algebra A B := f.toAlgebra
    have : Module.Flat A (E.X n) := hflat n
    change Module.Flat B (B ⊗[A] (E.X n))
    infer_instance
  · have := hGE
    infer_instance
  · have := hLE
    infer_instance
  · exact ⟨F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app E⟩

end DCAG.TorAmplitude
