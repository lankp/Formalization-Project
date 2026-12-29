/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TorAmplitude/ExtendScalars.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.RingHom.Flat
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

## Implementation notes

An upper bound `d` on the Tor dimension of `M` is Tor amplitude in `[-d, 0]` of `M[0]`, for a
certified derived tensor product in the sense of Stacks 0652; the two rings carry two unrelated
certified derived tensor products, since nothing identifies them. The bridge between them is
Stacks 0654, which rewrites Tor amplitude as the existence of a flat representative, a condition
that mentions no derived tensor product at all. Base change is then performed on that
representative: the terms stay flat by `Module.Flat.baseChange`, the strict bounds are preserved
because extension of scalars is applied termwise, and the identification in the derived category
holds because extension of scalars along a flat ring map is exact, so its localisation commutes
with `DerivedCategory.Q` (`CategoryTheory.Functor.mapDerivedCategoryFactors`) and with the
functor placing a module in degree zero
(`CategoryTheory.Functor.mapDerivedCategorySingleFunctor`).

## References

* [Stacks Project, Tag 066M](https://stacks.math.columbia.edu/tag/066M)
-/

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace DCAG.TorAmplitude

universe u

attribute [local instance] HasDerivedCategory.standard

@[expose] public section

/-- Extension of scalars along a flat ring map preserves finite limits, hence is exact. -/
public theorem preservesFiniteLimits_extendScalars {A B : Type u} [CommRing A] [CommRing B]
    {f : A →+* B} (hf : f.Flat) :
    PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} f) :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf

/-- Extension of scalars is additive, being a functor that preserves binary products. -/
public theorem additive_extendScalars {A B : Type u} [CommRing A] [CommRing B]
    {f : A →+* B} (hf : f.Flat) :
    (ModuleCat.extendScalars.{u, u, u} f).Additive :=
  have := preservesFiniteLimits_extendScalars hf
  (ModuleCat.extendScalars.{u, u, u} f).additive_of_preserves_binary_products

/-- Extension of scalars along a flat ring map carries a flat representative concentrated in
`[a, b]` to a flat representative concentrated in `[a, b]`.

The terms of the base-changed complex are flat over `B` because flatness is stable under base
change, the strict bounds survive because extension of scalars is applied in each degree, and
the identification in `D(B)` comes from exactness of extension of scalars. -/
public theorem hasFlatRepresentative_extendScalars {A B : Type u} [CommRing A] [CommRing B]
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

end

end DCAG.TorAmplitude
