/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjEulerSequence/Contraction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.StalkEpiMono
public import SchemeTheory.ConstructionsOfSchemes.ProjTrivialization.Basic
public import SchemeTheory.Divisors.ProjClosedSubschemeKernel
public import SchemeTheory.PropertiesOfSchemes.ProjPolyChart.Cover
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeFiniteFree

/-!
# The contraction map of the Euler sequence on projective space

Let `R` be a commutative ring, grade `R[T₀, …, Tₙ]` by total degree and write `X = Proj R[T]`
for projective `n`-space over `R`. Contraction with the coordinate `Tⱼ` is a morphism
`𝒪_X(-1) ⟶ 𝒪_X` of sheaves of modules, and the `n + 1` of them assemble into a morphism

`𝒪_X(-1)^{⊕ (n+1)} ⟶ 𝒪_X`

out of the direct sum, the row vector `(T₀, …, Tₙ)`. This file constructs that morphism and
proves it is an epimorphism; it is the surjection at the right-hand end of the Euler sequence.

Surjectivity is local and is witnessed by a splitting on each standard chart: on `D₊(Tᵢ)` the
element `Tᵢ` is invertible, so the `i`-th component of the row is already surjective there, the
preimage of a section being its quotient by `Tᵢ`. Since the charts `D₊(T₀), …, D₊(Tₙ)` cover
`X`, every section of `𝒪_X` is locally in the image.

## Main definitions

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.twistMulLeftInt`: multiplication by a homogeneous
  element of degree `k`, as a morphism `𝒪(d) ⟶ 𝒪(k + d)` of twisting sheaves, with the source
  degree `d` an arbitrary integer.

## Main results

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.twistMulLeftInt_apply`: multiplication by `a` acts
  on a section fibrewise as the localization of multiplication by `a`.

## Implementation notes

`AlgebraicGeometry.ProjectiveSpectrum.Proj.twistMulLeft` takes its source degree in `ℕ`, so it
does not reach the degree `-1` that the Euler sequence needs;
`AlgebraicGeometry.ProjectiveSpectrum.Proj.twistMulLeftInt` is the same construction with the
source degree an integer, and `twistMulLeftInt_natCast` records that it extends the former.
Both are `DCAG.AlgebraicGeometry.ProjSheafFunctoriality.associatedModuleSheafMap` applied to
`LinearMap.mulLeft`, the degree side condition being
`AlgebraicGeometry.ProjectiveSpectrum.Proj.mul_mem_integerGrading`.

The direct sum is `CategoryTheory.Limits.biproduct`. `HasFiniteBiproducts` is not an instance for
sheaves of modules in Mathlib — `CategoryTheory.Abelian.hasFiniteBiproducts` is deliberately only
a local instance there — and the global instance
`DCAG.AffineTilde.hasFiniteBiproducts_modules` is stated for
`AlgebraicGeometry.Scheme.Modules`, which is a semireducible definition, so it is not found for
the sheaves of modules over
`DCAG.AlgebraicGeometry.ProjTrivialization.projRingSheaf` that the twisting sheaves are. It is
therefore supplied here as a `local instance` at that spelling, from
`CategoryTheory.Limits.HasFiniteBiproducts.of_hasFiniteProducts`. Working at the
`projRingSheaf` spelling rather than transporting the family to
`AlgebraicGeometry.Scheme.Modules` is what keeps the opens of the site spelled
`TopologicalSpace.Opens (AlgebraicGeometry.ProjectiveSpectrum.top 𝒮)`, which is the spelling
`AlgebraicGeometry.ProjectiveSpectrum.basicOpen` and the trivializations use; the two spellings
of the opens are definitionally equal but not interchangeable at the transparency `⊓` and the
epimorphy criterion elaborate at.

`invCoordSection` is built directly, as the fraction `1 / Tᵢ` with its local-fraction witness,
rather than taken from
`DCAG.AlgebraicGeometry.ProjTrivialization.trivializingSection`. The latter is indexed by the
degree `n * d` of the trivializing element `f ^ n`, so at `f = Tᵢ`, `d = 1` and `n = -1` its
degree argument reads `(-1) * ((1 : ℕ) : ℤ)`; reducing that to `-1` *and* projecting to the
sections of the twisting sheaf is a single unification that exhausts the heartbeat budget. Built
directly, every degree in the file is already a closed literal: contraction with `Tⱼ` is
`twistMulLeftInt` at `k = 1` and `d = -1`, whose target degree `((1 : ℕ) : ℤ) + (-1)` is
definitionally `0`, and no transport along an equality of degrees is needed anywhere.

For the same reason `contraction_apply` is stated with its section argument typed as
`AlgebraicGeometry.ProjectiveSpectrum.Proj.moduleSections` rather than as the sections of the
twisting sheaf: the two are definitionally equal, but with the latter spelling the coercion has
to be redone inside `rw`'s keyed matching at every use.

Epimorphy is proved from the section-level criterion
`DCAG.SheafOfModules.StalkEpiMono.epi_of_exists_sections`, not from a stalk computation. The
splitting is already available over a whole open `W ⊆ D₊(Tᵢ)`, so passing to germs would only
add work, and the stalk of the associated sheaf of a graded module is not described in this
library.

`eulerContraction_app_biproduct_ι` is proved in term mode, by `congrArg` along
`biproduct_ι_comp_eulerContraction`, rather than by rewriting with it. Rewriting replaces a
morphism whose source object is `twistMinusOneFamily R n i` by one whose source object is
`twistingSheaf 𝒮 (-1)`; the two are definitionally equal, but `rw` must build a motive in which
the section argument is retyped, and elaborating that motive does not terminate within the
heartbeat budget. Fixing the type of the morphism in the `congrArg` motive avoids the retyping
altogether.

## References

* [Stacks Project, Tag 0FMH](https://stacks.math.columbia.edu/tag/0FMH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u w

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {S : Type u} [CommRing S] {σ : Type w} [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- Multiplication by a homogeneous element `a` of degree `k`, as a morphism
`𝒪_{Proj 𝒮}(d) ⟶ 𝒪_{Proj 𝒮}(k + d)` of twisting sheaves, for an arbitrary integer degree `d`.
Multiplication by `a` raises the degree of a homogeneous element by `k`, so it is a
degree-preserving map of the graded modules `S(d) ⟶ S(k + d)`. -/
def twistMulLeftInt {k : ℕ} (a : 𝒮 k) (d : ℤ) :
    twistingSheaf 𝒮 d ⟶ twistingSheaf 𝒮 ((k : ℤ) + d) :=
  DCAG.AlgebraicGeometry.ProjSheafFunctoriality.associatedModuleSheafMap 𝒮
    (twistGrading (S := S) 𝒮 d) (twistGrading (S := S) 𝒮 ((k : ℤ) + d))
    (LinearMap.mulLeft S (a : S)) <| by
      intro j x hx
      have h := mul_mem_integerGrading 𝒮 a.2 (j := j + d) hx
      have he : (k : ℤ) + (j + d) = j + ((k : ℤ) + d) := by ring
      rw [he] at h
      exact h

/-- Multiplication by `a` acts on a section of `𝒪(d)` fibrewise, as the localization of
multiplication by `a` at each homogeneous prime. -/
theorem twistMulLeftInt_apply {k : ℕ} (a : 𝒮 k) (d : ℤ)
    (U : (Opens (ProjectiveSpectrum.top 𝒮))ᵒᵖ) (s : (twistingSheaf 𝒮 d).val.obj U)
    (x : U.unop) :
    ((twistMulLeftInt 𝒮 a d).val.app U s).1 x =
      LocalizedModule.map x.1.asHomogeneousIdeal.toIdeal.primeCompl
        (LinearMap.mulLeft S (a : S)) (s.1 x) :=
  rfl

end AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace DCAG.AlgebraicGeometry.ProjEulerSequence

universe u

open DCAG.AlgebraicGeometry.ProjPolyChart
open DCAG.AlgebraicGeometry.ProjTrivialization

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The homogeneous ideal of a point of `Proj R[T₀, …, Tₙ]` is prime. -/
local instance (x : ProjectiveSpectrum.top (polyGrading R n)) :
    x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

end DCAG.AlgebraicGeometry.ProjEulerSequence

end
