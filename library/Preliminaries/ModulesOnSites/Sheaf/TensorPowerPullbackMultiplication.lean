/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerPullbackMultiplication.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparisonBraided
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerMapMultiplication
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerPullback

/-!
# Pullback commutes with the multiplication of the integral tensor powers

Let `f : X ⟶ Y` be a morphism of ringed spaces and `L` an invertible sheaf of `𝒪_Y`-modules.
`DCAG.TensorPowerPullback.pullbackIntPowIso` compares the integral tensor powers of Tag 01CU,
`f^*(L^{⊗ n}) ≅ (f^*L)^{⊗ n}`. This file proves that the comparison is **multiplicative**: it
carries the coherent multiplication `L^{⊗ n} ⊗ L^{⊗ m} ≅ L^{⊗ (n + m)}` of Tag 01CU for `L` to
the one for `f^*L`, in every pair of integer degrees.

## Main results

* `DCAG.TensorPowerPullback.isLeftUnital_pullback`,
  `isRightUnital_pullback`, `isNaturalLeft_pullback`, `isNaturalRight_pullback`,
  `isAssociative_pullback` and `isSymmetric_pullback`: the six compatibilities of the comparison
  of Tag 01CD that the multiplicativity statement takes as inputs, supplied for the pullback.
* `DCAG.TensorPowerPullback.pullbackIntPowIso_coherentMulIso`: **the comparison of integral
  tensor powers is multiplicative.**

## Implementation notes

The work is done abstractly in
`Preliminaries.ModulesOnSites.Sheaf.TensorPowerMapMultiplication`, for any functor
compatible with the tensor product of Tag 01CA; this file only supplies the six compatibilities.
Each is the corresponding lemma of `DCAG.PullbackTensorCoherence`, retyped from the whiskering
and unitor vocabulary of the monoidal structure to the
`DCAG.SheafOfModules.TensorPower.tensorSheafMapIso` and
`DCAG.SheafOfModules.tensorLeftFunctorObjUnitIso` vocabulary of the coherence structure of
Tag 01CU.

**No `@[stacks]` attribute.** Tag 01CD is carried by `DCAG.RingedSpace.comparisonIso` and
Tag 01CU by the integral tensor powers with their coherent multiplication; the compatibility
below is a consequence of those, not a further assertion of the source.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

open DCAG.RingedSpace DCAG.PullbackTensorCoherence

open DCAG.SheafOfModules.TensorPower

universe u

namespace DCAG.TensorPowerPullback

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory
  DCAG.PullbackTensorCoherence.braidedCategory

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- **The comparison of Tag 01CD as a tensorator in both slots**, `f^*(M ⊗ N) ≅ f^*M ⊗ f^*N`.
`DCAG.TensorPowerPullback.pullbackTensorFactorIso` is its restriction to a fixed second
factor, which is what the comparison of tensor powers consumes. -/
def pullbackTensorator (M N : SheafOfModules.{u} (structureRingSheaf Y)) :
    (pullbackFunctor f).obj (M ⊗ N) ≅
      (pullbackFunctor f).obj M ⊗ (pullbackFunctor f).obj N :=
  asIso (pullbackTensorComparison f M N)

variable (L : SheafOfModules.{u} (structureRingSheaf Y))
  [DCAG.SheafOfModules.IsInvertible Y.presheaf (isSheafStructure Y) L]

/-! ### The six compatibilities of the comparison of Tag 01CD -/

/-- The comparison of Tag 01CD is natural in the first variable. -/
theorem isNaturalLeft_pullback :
    IsNaturalLeft Y.presheaf (isSheafStructure Y) X.presheaf (isSheafStructure X)
      (pullbackFunctor f) (pullbackTensorator f) :=
  fun u => pullbackTensorComparison_naturality_left f u

/-- The comparison of Tag 01CD is natural in the second variable. -/
theorem isNaturalRight_pullback :
    IsNaturalRight Y.presheaf (isSheafStructure Y) X.presheaf (isSheafStructure X)
      (pullbackFunctor f) (pullbackTensorator f) :=
  fun v => pullbackTensorComparison_naturality_right f v

/-- The comparison of Tag 01CD is compatible with the associativity constraint of Tag 01CA. -/
theorem isAssociative_pullback :
    IsAssociative Y.presheaf (isSheafStructure Y) X.presheaf (isSheafStructure X)
      (pullbackFunctor f) (pullbackTensorator f) :=
  fun A N P => pullbackTensorComparison_associator f A N P

/-- The comparison of Tag 01CD is compatible with the symmetry constraint of Tag 01CA. -/
theorem isSymmetric_pullback :
    IsSymmetric Y.presheaf (isSheafStructure Y) X.presheaf (isSheafStructure X)
      (pullbackFunctor f) (pullbackTensorator f) :=
  fun A N => pullbackTensorComparison_braiding f A N

/-- The comparison of Tag 01CD is compatible with the left unit constraints of Tag 01CA. -/
theorem isLeftUnital_pullback :
    IsLeftUnital Y.presheaf (isSheafStructure Y) X.presheaf (isSheafStructure X)
      (pullbackFunctor f) (pullbackTensorator f) (pullbackUnitSheafIso f) :=
  fun M => pullbackTensorComparison_leftUnitor f M

/-- The comparison of Tag 01CD is compatible with the right unit constraints of Tag 01CA. -/
theorem isRightUnital_pullback :
    IsRightUnital Y.presheaf (isSheafStructure Y) X.presheaf (isSheafStructure X)
      (pullbackFunctor f) (pullbackTensorator f) (pullbackUnitSheafIso f) := by
  intro M
  rw [tensorSheafMapIso_refl_left X.presheaf (isSheafStructure X)
      ((pullbackFunctor f).obj M) (pullbackUnitSheafIso f),
    ← DCAG.SheafOfModules.rightUnitor_eq_tensorSheafRightUnitor X.presheaf (isSheafStructure X),
    ← DCAG.SheafOfModules.rightUnitor_eq_tensorSheafRightUnitor Y.presheaf (isSheafStructure Y)]
  exact pullbackTensorComparison_rightUnitor f M

/-! ### Multiplicativity -/

/-- **Pullback commutes with the multiplication of the integral tensor powers**: the comparison
`f^*(L^{⊗ n}) ≅ (f^*L)^{⊗ n}` carries the coherent multiplication of Tag 01CU for `L` to the one
for `f^*L`, in every pair of integer degrees. -/
theorem pullbackIntPowIso_coherentMulIso (n m : ℤ) :
    (pullbackFunctor f).map
          (coherentMulIso Y.presheaf (isSheafStructure Y) L n m).hom ≫
        (pullbackIntPowIso f L (n + m)).hom =
      (pullbackTensorator f (tensorPower Y.presheaf (isSheafStructure Y) L n)
          (tensorPower Y.presheaf (isSheafStructure Y) L m)).hom ≫
        (tensorSheafMapIso X.presheaf (isSheafStructure X) (pullbackIntPowIso f L n)
          (pullbackIntPowIso f L m)).hom ≫
        (coherentMulIso X.presheaf (isSheafStructure X)
          ((pullbackFunctor f).obj L) n m).hom :=
  map_coherentMulIso_tensorPowerComparison Y.presheaf (isSheafStructure Y) X.presheaf
    (isSheafStructure X) (pullbackFunctor f) L (pullbackTensorator f)
    (pullbackUnitSheafIso f) (isLeftUnital_pullback f) (isRightUnital_pullback f)
    (isNaturalLeft_pullback f) (isNaturalRight_pullback f) (isAssociative_pullback f)
    (isSymmetric_pullback f) n m

end DCAG.TensorPowerPullback

end
