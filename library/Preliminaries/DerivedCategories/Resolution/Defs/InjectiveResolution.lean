/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/Resolution/Defs/InjectiveResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.CochainComplexPlus
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Injective resolutions of cochain complexes

An injective resolution of a cochain complex `K` is a quasi-isomorphism from `K` to a bounded below
complex of injective objects. Mathlib's `CategoryTheory.InjectiveResolution X` is an injective
resolution, indexed by `ℕ`, of an object `X`.

## Main definitions

* `CochainComplex.InjectiveResolution`

## References

* [Stacks, Tag 013I](https://stacks.math.columbia.edu/tag/013I)
-/

@[expose] public section

universe v u

open CategoryTheory Limits

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [CategoryWithHomology C]

/-- An injective resolution of a cochain complex `K` in a category `C`: a bounded below cochain
complex `cocomplex` of injective objects of `C`, together with a quasi-isomorphism
`ι : K ⟶ cocomplex`. -/
@[stacks 013I, sga "2 VIII 1.3", sga "4½ Etat_0 3.1.8" "injective case"]
structure InjectiveResolution (K : CochainComplex C ℤ) where
  /-- The resolving complex. -/
  cocomplex : CochainComplex C ℤ
  /-- The resolving complex is bounded below. -/
  boundedBelow : CochainComplex.plus C cocomplex
  /-- Each term of the resolving complex is injective. -/
  injective : ∀ n, Injective (cocomplex.X n) := by infer_instance
  /-- The morphism from `K`. -/
  ι : K ⟶ cocomplex
  /-- The morphism from `K` is a quasi-isomorphism. -/
  quasiIso : QuasiIso ι := by infer_instance

attribute [instance] InjectiveResolution.injective InjectiveResolution.quasiIso

end CochainComplex
