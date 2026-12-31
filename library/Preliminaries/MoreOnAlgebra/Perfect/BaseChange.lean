/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.TensorProduct.Finite
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.Perfect.Basic
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars

/-!
# Perfect complexes and extension of scalars

Derived extension of scalars along a homomorphism of commutative rings `f : A → B` preserves perfect
objects: termwise extension of scalars of a bounded complex of finite projective modules is one.

## Main results

* `DCAG.Perfect.isPerfect_derivedExtensionScalars_of_comparison`: the case of a functor that
  agrees with termwise extension of scalars on bounded above complexes of projective modules.
* `DCAG.Perfect.isPerfect_derivedExtensionScalars`: the derived functor.

## References

* [Stacks Project, Tag 066W](https://stacks.math.columbia.edu/tag/066W)
-/

@[expose] public section

open CategoryTheory

universe uA uB v

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Perfect

variable {A : Type uA} {B : Type uB} [CommRing A] [CommRing B]

/-- Let `F : D(A) ⥤ D(B)` be a functor with a comparison `c` to termwise extension of scalars along
`f : A → B` that is an isomorphism at bounded above complexes of projective modules. Then `F`
preserves perfect objects. -/
theorem isPerfect_derivedExtensionScalars_of_comparison (f : A →+* B)
    [(ModuleCat.extendScalars.{uA, uB, max v uA uB} f).Additive]
    (F : DerivedCategory (ModuleCat.{max v uA uB} A) ⥤
      DerivedCategory (ModuleCat.{max v uA uB} B))
    (c : DerivedCategory.Q ⋙ F ⟶
      (ModuleCat.extendScalars.{uA, uB, max v uA uB} f).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (hc : ∀ (P : CochainComplex (ModuleCat.{max v uA uB} A) ℤ) (n : ℤ), P.IsStrictlyLE n →
      (∀ i : ℤ, Projective (P.X i)) → IsIso (c.app P))
    (K : DerivedCategory (ModuleCat.{max v uA uB} A)) (hK : IsPerfect K) :
    IsPerfect (F.obj K) := by
  obtain ⟨P, a, b, _, _, hfin, hproj, ⟨e⟩⟩ := hK
  let : Algebra A B := f.toAlgebra
  have := hc P b ‹_› fun i ↦ inferInstance
  exact ⟨((ModuleCat.extendScalars.{uA, uB, max v uA uB} f).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj P, a, b, inferInstance, inferInstance,
    fun i ↦ inferInstanceAs (Module.Finite B (TensorProduct A B (P.X i))),
    fun i ↦ inferInstanceAs (Module.Projective B (TensorProduct A B (P.X i))),
    ⟨F.mapIso e ≪≫ asIso (c.app P)⟩⟩

/-- **Stacks 066W.** Let `f : A → B` be a homomorphism of commutative rings and let `K` be a perfect
object of `D(A)`. Then `K ⊗ᴸ_A B` is a perfect object of `D(B)`. -/
@[stacks 066W]
theorem isPerfect_derivedExtensionScalars (f : A →+* B)
    (K : DerivedCategory (ModuleCat.{max v uA uB} A)) (hK : IsPerfect K) :
    IsPerfect ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{uA, uB, v}
      f).functor.obj K) :=
  have := ModuleCat.additive_extendScalars.{uA, uB, max v uA uB} f
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{uA, uB, v} f
  isPerfect_derivedExtensionScalars_of_comparison.{uA, uB, v} f D.functor D.comparison
    (fun P n _ _ ↦ D.comparison_isIso_of_projective P n) K hK

end DCAG.Perfect
