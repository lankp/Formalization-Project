/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Kaehler/KatzOdaDifferential.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.ExteriorPower.WedgeFiltration
public import Preliminaries.CommutativeAlgebra.Kaehler.BaseChange
public import Preliminaries.CommutativeAlgebra.ExteriorPower.Wedge
public import Preliminaries.CommutativeAlgebra.DeRham.PolynomialQuasiIso
public import Preliminaries.CommutativeAlgebra.DeRham.PolynomialHomotopy
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.Det
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.Invertible
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.Localization
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.RankStrata
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.DeRham.Basic

/-!
# The differentials of the graded pieces of `Ω^•_{B/R}`

Let `R → A → B` be ring maps and filter `⋀^• Ω_{B/R}` by the forms pulled back from `A`. The de
Rham differential preserves the filtration and is `A`-linear on its graded pieces
(`StacksFrontier.RingTheory.Kaehler.KatzOdaFunctorial`), so each graded piece
`gr^k = F^k / F^{k+1}` is a complex of `A`-modules. This file builds these differentials and
shows that the identification

`⋀ᵏ_A Ω_{A/R} ⊗_A gr^0_m ≅ gr^k_{k+m}`,  `a ⊗ [η] ↦ (-1)^{km} [a ∧ η]`

of `StacksFrontier.RingTheory.Kaehler.KatzOdaTensor`, twisted by the sign `(-1)^{km}`, commutes with
the differentials `1 ⊗ d` and `d`: by the Leibniz rule
`d(a ∧ η) = da ∧ η + (-1)^k a ∧ dη`, and `da ∧ η` lies in `F^{k+1}`. Equivalently the untwisted
map is wedging with `a` on the right, `[η ∧ a]`.

## References

* [Stacks Project, Section 0FMK](https://stacks.math.columbia.edu/tag/0FMK)
* [Stacks Project, Tag 0FUM](https://stacks.math.columbia.edu/tag/0FUM)
-/

@[expose] public section

open scoped TensorProduct

universe u

namespace KaehlerDifferential

variable (R A B : Type u) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra A B]
  [Algebra R B] [IsScalarTower R A B]

local notation "F" => exteriorPower.wedgeStep (mapBaseChange R A B)

end KaehlerDifferential
