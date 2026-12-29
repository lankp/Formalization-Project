/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PseudoCoherence/ModuleInDegreeZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.SingleHomology
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Preliminaries.CohomologyOfSheaves.ImmersionIndependence
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.FiniteFreeRepresentation
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.CohomologyFiniteness

/-!
# Pseudo-coherence of a sheaf of modules placed in degree zero

Let `F` be a sheaf of `𝒪_X`-modules on a ringed space `X` and let `F[0]` be the object of the
derived category it defines, concentrated in degree zero. Then

* `F[0]` is `0`-pseudo-coherent if and only if `F` is of finite type, and
* `F[0]` is `(-1)`-pseudo-coherent if and only if `F` is finitely presented.

In both cases the forward implication is the finiteness of the top cohomology sheaf of a
pseudo-coherent complex ([Stacks, Tag 08DN]), applied to `F[0]`, whose cohomology is `F` in
degree `0` and zero elsewhere. The converse constructions are explicit: a finite family of local
generating sections gives an epimorphism `𝒪_U^{⊕n} ↠ F|_U`, and `𝒪_U^{⊕n}[0] ⟶ F|_U[0]` is then
a strictly perfect approximation in degrees `≥ 0`; a finite local presentation gives a two-term
complex `𝒪_U^{⊕r} ⟶ 𝒪_U^{⊕n}` in degrees `-1, 0` mapping to `F|_U[0]` by an isomorphism on
cohomology in every degree, hence a strictly perfect approximation in degrees `≥ -1`.

## Main results

In the namespace `AlgebraicGeometry.RingedSpace`:

## Implementation notes

The two-term complex is Mathlib's `HomologicalComplex.double`, and the comparison with `F|_U[0]`
is `HomologicalComplex.mkHomFromDouble`. That this comparison is an isomorphism on degree-zero
cohomology is `isIso_homologyMap_double`, proved by exhibiting both sides as cokernels: the
degree-zero short complex of the two-term complex has zero differential out of degree zero, so
its homology is the cokernel of its differential in, and the presentation says exactly that this
cokernel is the module.

Approximations are built in two steps. `exists_approximation_of_epi` and
`exists_approximation_of_cokernel` produce an approximation of the degree-zero complex on a
module over the restricted ringed space, with no mention of `restrictComplex`; then
`exists_approximation_restrictComplex` transports it along `restrictComplexSingleIso`. Keeping
the identification of `restrictComplex (F[0]) U` with `(F|_U)[0]` to that one small declaration
is what makes the approximations elaborate: produced inside a single `refine` alongside
metavariables for the ringed space and the index type, that same identification does not.

The local data of finite type and of finite presentation lives on the slice site over the
neighbourhood, while strictly perfect approximations live on the restricted ringed space, so the
generating sections and the presentation are transported along
`AlgebraicGeometry.RingedSpace.PseudoCoherence.sheafOfModulesEquivRestrict`.

## References

* [Stacks Project, Lemma 20.46.13 (09V9)](https://stacks.math.columbia.edu/tag/09V9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

attribute [local instance] AlgebraicGeometry.RingedSpace.overToRestricted_additive
  AlgebraicGeometry.RingedSpace.overToRestricted_isEquivalence

universe v' u'

namespace AlgebraicGeometry.RingedSpace

universe u d

variable {X : RingedSpace.{u, u}}

/-- A free sheaf of `𝒪_X`-modules on a finite index type is a direct summand of a finite free
module: it is isomorphic to `𝒪_X^{⊕ n}` for `n` the cardinality of the index type. -/
theorem isDirectSummandOfFiniteFree_free (X : RingedSpace.{u, u}) (I : Type u) [Finite I] :
    IsDirectSummandOfFiniteFree
      (SheafOfModules.free (R := structureSheafOfRings X) I) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  refine (isDirectSummandOfFiniteFree_iff_retract _).mpr
    ⟨Fintype.card I, ⟨Iso.retract (Iso.trans ?_
      (AlgebraicGeometry.RingedSpace.finiteFreeIsoFree X _).symm)⟩⟩
  exact (SheafOfModules.freeFunctor (R := structureSheafOfRings X)).mapIso
    (Equiv.toIso ((Fintype.equivFin I).trans Equiv.ulift.symm))

end AlgebraicGeometry.RingedSpace

end
