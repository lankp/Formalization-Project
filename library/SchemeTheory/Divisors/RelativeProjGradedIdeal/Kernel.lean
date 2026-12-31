/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjGradedIdeal/Kernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.Duality.IdealPowerDegreeFiltration
public import SchemeTheory.Divisors.RelativeProjGradedIdeal.SectionwiseQuotient

/-!
# The graded ideal cut out by a homomorphism of sheaf-level graded algebras

Let `ψ : 𝒜 ⟶ ℬ` be a homomorphism of quasi-coherent graded algebras over a scheme `S`. The
homogeneous local sections of `𝒜` that `ψ` sends to zero form a graded ideal with quasi-coherent
pieces.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjGradedIdeal.kernelGradedIdeal`: the graded ideal `ker ψ` cut
  out by a homomorphism of sheaf-level graded algebras: in degree `n` the sectionwise kernel of
  `ψ_n`, an `𝒪_S`-submodule of `𝒜_n`
* `…quotByKernel`: the quotient `𝒜/ker ψ`, as sheaf-level graded algebra data
* `…quotMkKernel`: the quotient homomorphism `𝒜 ⟶ 𝒜/ker ψ`

## Main results

* `…mem_kernelGradedIdeal_iff`: a homogeneous local section lies in `ker ψ` exactly when `ψ` kills
  it
* `…isQuasicoherent_kernelGradedIdeal_piece`
* `…isQuasicoherentQuotPieces_kernelGradedIdeal`: every homogeneous piece of `𝒜/ker ψ` is
  quasi-coherent
* `…surjectiveOnAffineSections_quotMkKernel`: the quotient homomorphism is degreewise surjective on
  the sections over the affine opens of the base

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 0801](https://stacks.math.columbia.edu/tag/0801)
* [Stacks Project, Tag 01LB](https://stacks.math.columbia.edu/tag/01LB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjMapDomain

namespace DCAG.AlgebraicGeometry.RelativeProjGradedIdeal

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

universe u

variable {S : Scheme.{u}} {𝒜 ℬ : SheafGradedAlgebra S} (ψ : SheafGradedAlgebraHom 𝒜 ℬ)

/-! ### The kernel of a homomorphism of graded algebras, as a graded ideal -/

/-- A product of homogeneous local sections one of whose factors `ψ` kills is killed by `ψ`: the
product law of `ψ` and additivity of the multiplication of `ℬ` in its first variable. -/
theorem app_mul_eq_zero_of_left (i j : ℤ) (U : S.Opens) {x : Γ(𝒜.piece i, U)}
    (hx : (ψ.app i).app U x = 0) (b : Γ(𝒜.piece j, U)) :
    (ψ.app (i + j)).app U ((𝒜.mul i j).app U x b) = 0 := by
  rw [ψ.app_mul i j U x b, hx, map_zero, AddMonoidHom.zero_apply]

/-- The sectionwise kernels of `ψ` absorb multiplication by an arbitrary homogeneous local
section, which is the ideal property of the degreewise kernel. -/
theorem mul_mem_kernelSubmodule (i j : ℤ) (U : S.Opens) {x : Γ(𝒜.piece i, U)}
    (hx : x ∈ (DCAG.Algebraization.kernelSubmodule (ψ.app i)).toSubmodule.obj (op U))
    (b : Γ(𝒜.piece j, U)) :
    (𝒜.mul i j).app U x b ∈
      (DCAG.Algebraization.kernelSubmodule (ψ.app (i + j))).toSubmodule.obj (op U) :=
  (AlgebraicGeometry.mem_kernelSubmodule_iff (ψ.app (i + j)) U _).2
    (app_mul_eq_zero_of_left ψ i j U
      ((AlgebraicGeometry.mem_kernelSubmodule_iff (ψ.app i) U x).1 hx) b)

/-- The graded ideal `ker ψ` cut out by a homomorphism of sheaf-level graded algebras: in degree `n`
the sectionwise kernel of `ψ_n`, an `𝒪_S`-submodule of `𝒜_n`. -/
def kernelGradedIdeal : GradedIdeal 𝒜 where
  piece n := DCAG.Algebraization.kernelSubmodule (ψ.app n)
  mul_mem i j U := mul_mem_kernelSubmodule ψ i j U

/-- A homogeneous local section lies in `ker ψ` exactly when `ψ` kills it. -/
theorem mem_kernelGradedIdeal_iff (n : ℤ) (U : S.Opens) (a : Γ(𝒜.piece n, U)) :
    a ∈ ((kernelGradedIdeal ψ).piece n).toSubmodule.obj (op U) ↔ (ψ.app n).app U a = 0 :=
  AlgebraicGeometry.mem_kernelSubmodule_iff (ψ.app n) U a

/-- Every piece of `ker ψ` is quasi-coherent, with no hypothesis: the sectionwise kernel is the
categorical kernel of a morphism of quasi-coherent modules, every piece of a `SheafGradedAlgebra`
being quasi-coherent. -/
theorem isQuasicoherent_kernelGradedIdeal_piece (n : ℤ) :
    (((kernelGradedIdeal ψ).piece n).toSheafOfModules : S.Modules).IsQuasicoherent :=
  DCAG.Duality.isQuasicoherent_kernelSubmodule (ψ.app n) (𝒜.isQuasicoherent n)
    (ℬ.isQuasicoherent n)

/-- Every homogeneous piece of `𝒜/ker ψ` is quasi-coherent. -/
theorem isQuasicoherentQuotPieces_kernelGradedIdeal :
    IsQuasicoherentQuotPieces 𝒜 (kernelGradedIdeal ψ) :=
  isQuasicoherentQuotPieces 𝒜 (kernelGradedIdeal ψ) (isQuasicoherent_kernelGradedIdeal_piece ψ)

/-! ### The quotient by the kernel -/

/-- The quotient `𝒜/ker ψ`, as sheaf-level graded algebra data. -/
def quotByKernel : SheafGradedAlgebra S :=
  quotSheafGradedAlgebra 𝒜 (kernelGradedIdeal ψ) (isQuasicoherentQuotPieces_kernelGradedIdeal ψ)

/-- The quotient homomorphism `𝒜 ⟶ 𝒜/ker ψ`. -/
def quotMkKernel : SheafGradedAlgebraHom 𝒜 (quotByKernel ψ) :=
  quotMk 𝒜 (kernelGradedIdeal ψ) (isQuasicoherentQuotPieces_kernelGradedIdeal ψ)

/-- The quotient homomorphism is degreewise surjective on the sections over the affine opens of the
base. -/
theorem surjectiveOnAffineSections_quotMkKernel :
    ProjBundleSurjection.SurjectiveOnAffineSections (quotMkKernel ψ) :=
  surjectiveOnAffineSections_quotMk 𝒜 (kernelGradedIdeal ψ)
    (isQuasicoherentQuotPieces_kernelGradedIdeal ψ) (isQuasicoherent_kernelGradedIdeal_piece ψ)

end DCAG.AlgebraicGeometry.RelativeProjGradedIdeal

end
