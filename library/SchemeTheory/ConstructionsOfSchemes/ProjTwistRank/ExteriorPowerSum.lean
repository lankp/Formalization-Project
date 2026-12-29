/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistRank/ExteriorPowerSum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerDegreeOne
public import Preliminaries.ModulesOnSites.Sheaf.FlatCoproduct
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerProdSheaf
public import Preliminaries.ModulesOnSites.Sheaf.TensorProductRightExact
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafUnitSections
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjKoszulComplex.LocallyFree
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.TwistPowers

/-!
# The exterior powers of a finite direct sum of line bundles

Let `X` be a scheme and let `L₀, …, L_N` be sheaves of modules on it. The Künneth decomposition
of an exterior power of a direct sum identifies `⋀ⁿ(L₀ ⊕ ⋯ ⊕ L_N)` with
`⨁_{p + q = n} (⋀ᵖ L₀ ⊗ ⋀^q (L₁ ⊕ ⋯ ⊕ L_N))`, so an induction on the number of summands
decomposes an exterior power of a finite direct sum into tensor products of exterior powers of
the individual summands. When each `Lᵢ` is a line bundle only the exterior powers of degree `0`
and `1` survive — all higher ones vanish, a line bundle having rank one — and the decomposition
collapses to the two-term *Pascal recursion*

`⋀^{q+1}(L₀ ⊕ M) ≅ ⋀^{q+1} M ⊕ (L₀ ⊗ ⋀^q M)`,     `M = L₁ ⊕ ⋯ ⊕ L_N`,

whose solution for `N + 1` copies of one line bundle `L` is `binom(N + 1, p)` copies of `L^{⊗p}`.

This file proves the recursion. On `ℙⁿ_R = Proj R[T₀, …, Tₙ]` with `L = 𝒪(-1)` the three
remaining ingredients of the closed form are also proved here: the tensor product of two Serre
twists is their sum, `𝒪(a) ⊗ 𝒪(b) ≅ 𝒪(a + b)`; the structure sheaf is a unit for the tensor
product; and tensoring with a fixed sheaf distributes over a finite direct sum. Composing them
into `⋀^p(𝒪(-1)^{⊕(n+1)}) ≅ 𝒪(-p)^{⊕binom(n+1,p)}` is *not* done here.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjTwistRank.tensorTwistingSheafIso`: `𝒪(a) ⊗ 𝒪(b) ≅ 𝒪(a + b)` on
  `ℙⁿ_R`, at the tensor-product spelling the Künneth decomposition uses.

## Implementation notes

The ambient category is written
`SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)` throughout, rather than
`AlgebraicGeometry.Scheme.Modules Y`. That is the canonical description of the structure sheaf of
`Y` as a sheaf of rings, and it is the one `DCAG.SheafOfModules.Tensor.sheafTensor`,
`AlgebraicGeometry.SheafOfModules.algebras` and
`DCAG.SheafOfModules.TensorLocalProperties.tensorSheafRight` are stated over, so the exterior
powers, the Künneth summands and the distributivity isomorphism are all objects of one and the
same category.

`DCAG.SheafOfModules.Tensor.ringSheaf` is a plain definition, so instance search does not see
through it to the instances the library carries at other descriptions of the same sheaf of rings.
The three instances this file needs are therefore named at the canonical spelling, as the theorems
`hasFiniteBiproducts_ringSheaf`, `hasBinaryBiproducts_ringSheaf` and
`hasColimitsOfShape_discrete_ringSheaf` below, and declared local instances: the first two are the
finite and binary biproducts of an additive category with the corresponding products, and the
third is `DCAG.SheafOfModules.FlatCoproduct.hasColimitsOfShape_discrete`, which is what the
coproduct over the antidiagonal index set of the Künneth decomposition needs. The library's
universally quantified biproduct and colimit instances cannot be used in their place: they are
stated for `SheafOfModules.{max u v}`, and `max ?u ?v =?= u` is not a constraint the universe
unifier solves, so instance search never applies them to a category of sheaves of modules in a
single universe.

Two uses are not served by those local instances and pass what they need explicitly instead. The
exterior powers of `Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerProdSheaf` are
valued in the `CategoryTheory.Sheaf.toRingCat` description of the same sheaf of rings, so an
expression whose ambient category is read off one of them lands at that description and the
instances above do not reach it. A type ascription on the object does not help: the ambient
category of an application is taken from the *inferred* type of the argument, not from the
ascription. So the binary biproduct of `exteriorPowerSplitIso` names its category and supplies its
`CategoryTheory.Limits.HasBinaryBiproduct` as a term, and the two biproducts of
`tensorBiproductIso` name their category as `CategoryTheory.Limits.biproduct (C := ...)`, where it
is otherwise fixed by the functor the biproduct is fed to.

`DCAG.AlgebraicGeometry.ProjTwistRank.tail_total` is proved with `simp only` and not with
`rw`: the identity `𝟙 (⨁ g)` on the right makes `rw [Category.comp_id]` attempt
`biproduct.π g 0 ≫ biproduct.ι g 0 =?= 𝟙 ?X`, and that unification exhausts the heartbeat budget
in this category, whereas `simp only` discriminates on the head symbol and never tries it.

## References

* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 01MT](https://stacks.math.columbia.edu/tag/01MT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.AlgebraicGeometry.ProjTwistRank

open DCAG.AlgebraicGeometry.ProjPolyChart
open DCAG.AlgebraicGeometry.ProjTrivialization
open AlgebraicGeometry.ProjectiveSpectrum.Proj

/-! ### The instances of the ambient category -/

/-- Finite biproducts in the category of sheaves of modules on a scheme, at the canonical
`DCAG.SheafOfModules.Tensor.ringSheaf` spelling of its structure sheaf: a category of sheaves of
modules is additive and has finite products. -/
theorem hasFiniteBiproducts_ringSheaf (Y : Scheme.{u}) :
    HasFiniteBiproducts (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- Binary biproducts in the same category, for the same reason. -/
theorem hasBinaryBiproducts_ringSheaf (Y : Scheme.{u}) :
    HasBinaryBiproducts (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)) :=
  HasBinaryBiproducts.of_hasBinaryProducts

attribute [local instance] hasFiniteBiproducts_ringSheaf

/-- Coproducts indexed by a type in the universe of the space, in the same category. The index set
of the Künneth decomposition is an antidiagonal lifted into that universe, so the coproduct over it
needs this and not just finite biproducts. -/
theorem hasColimitsOfShape_discrete_ringSheaf (Y : Scheme.{u}) (ι : Type u) :
    HasColimitsOfShape (Discrete ι) (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)) :=
  DCAG.SheafOfModules.FlatCoproduct.hasColimitsOfShape_discrete
    (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf) ι

/-! ### Collapsing the surviving summands -/

section Twists

variable (R : Type u) [CommRing R] (n : ℕ)

/-- **`𝒪(a) ⊗ 𝒪(b) ≅ 𝒪(a + b)` on `ℙⁿ_R`**, at the tensor product the Künneth summands are
written with. Multiplication of twists is an isomorphism because `R[T₀, …, Tₙ]` is generated in
degree one over `R`. -/
def tensorTwistingSheafIso (a b : ℤ) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor ((_root_.AlgebraicGeometry.Proj (polyGrading R
      n)).sheaf)).obj (twistingSheaf (polyGrading R n) a)).obj (twistingSheaf (polyGrading R n) b) ≅
      twistingSheaf (polyGrading R n) (a + b) :=
  @asIso _ _ _ _ (DCAG.AlgebraicGeometry.ProjInvertibleLocus.twistMultiplicationMap
      (polyGrading R n) a b)
    (DCAG.AlgebraicGeometry.ProjRepresentsF1.isIso_twistMultiplicationMap_of_adjoin
      (polyGrading R n)
      (DCAG.AlgebraicGeometry.ProjKoszulComplex.adjoin_degree_one_polyGrading R n) a b)

end Twists

end DCAG.AlgebraicGeometry.ProjTwistRank

end
