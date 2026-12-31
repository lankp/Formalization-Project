/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/StandardModelMonoidalClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageDuality
public import Mathlib.CategoryTheory.Adjunction.Parametrized
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Whiskering
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorMonoidalClosed
public import Preliminaries.CohomologyOnSites.InternalHom.SliceDerivedBiduality

/-!
# `D(𝒪_X)` at the standard model is closed symmetric monoidal

For a scheme `X`, the derived category `D(𝒪_X)` at `CategoryTheory.HasDerivedCategory.standard`
carries a symmetric monoidal structure ([Stacks, Tag 0FPT]) whose tensor product is the derived
tensor product `- ⊗ᴸ -` on the nose, and the adjunctions `- ⊗ᴸ B ⊣ R𝓗om(B, -)` ([Stacks, Tag 08J8])
make it closed, with internal hom `R𝓗om(B, -)` on the nose.

## Main definitions

* `DCAG.Duality.TwistedInverseImageDuality.stdMonoidal`, `stdSymmetric` — the symmetric monoidal
  structure, with `curriedTensor = tensor X` by `rfl`.
* `DCAG.Duality.TwistedInverseImageDuality.stdMonoidalClosed` — the closed structure, with
  `ihom B = R𝓗om(B, -)` by `rfl`.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory Opposite

universe u

namespace DCAG.Duality.TwistedInverseImageDuality

attribute [local instance 10000] HasDerivedCategory.standard

variable (X : Scheme.{u})

/-- The monoidal structure of `D(𝒪_X)` at the standard model whose tensor product is the derived
tensor product `tensor X` ([Stacks, Tag 0FPT]). -/
@[instance_reducible]
def stdMonoidal : MonoidalCategory (Std X) :=
  RingedSite.derivedTensorMonoidal (DCAG.SheafOfModules.ringedSite X.sheaf)

/-- The symmetry of `stdMonoidal`, which exchanges two complexes with the Koszul sign
([Stacks, Tag 0FPT]). -/
@[instance_reducible]
def stdSymmetric : @SymmetricCategory (Std X) _ (stdMonoidal X) :=
  RingedSite.derivedTensorSymmetric (DCAG.SheafOfModules.ringedSite X.sheaf)

attribute [local instance] stdMonoidal stdSymmetric

/-- The braiding identifies `(tensor X).flip`, the bifunctor `B ↦ (- ⊗ᴸ B)`, with
`curriedTensor`, the bifunctor `B ↦ (B ⊗ᴸ -)`. -/
def flipTensorIso : (tensor X).flip ≅ curriedTensor (Std X) :=
  RingedSite.derivedTensorFlipIso (DCAG.SheafOfModules.ringedSite X.sheaf)

/-- **`D(𝒪_X)` at the standard model is monoidal closed**, with internal hom `R𝓗om(B, -)`. -/
@[instance_reducible]
def stdMonoidalClosed : MonoidalClosed (Std X) where
  closed B :=
    { rightAdj := (sheafHom X).obj (op B)
      adj := (tensorHomAdjunction X B).ofNatIsoLeft ((flipTensorIso X).app B) }

end DCAG.Duality.TwistedInverseImageDuality

end
