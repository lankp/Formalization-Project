/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleThickeningDevissage/PushforwardPullbackQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Quasicoherent
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.CohomologyOfSchemes.AmpleThickeningDevissage.GradedUnitUngraded
public import SchemeTheory.ConstructionsOfSchemes.Constructions.GradedAlgebraSheafQuasicoherent

/-!
# `v_* v^* A` is quasi-coherent, degreewise and as an ungraded algebra sheaf

Let `v : V ⟶ X` be a closed immersion of schemes and `A` a sheaf of graded `𝒪_X`-algebras.  This
file proves that `v_* v^* A` — `DCAG.AmpleThickeningDevissage.pushforwardPullbackGradedAlgebra`,
the right-hand term of the graded square-zero extension
`0 → ⨁_m 𝓘 · A_m → ⨁_m A_m → ⨁_m v_* v^* A_m → 0` of [Stacks Project, Tag 09MS] — vanishes in
the degrees where `A` does and is quasi-coherent in the degrees where `A` is, and draws the
conclusion `DCAG.RelativeSpec.isQuasicoherent_gradedAlgebraSheaf` asks for: its ungraded
realization is a quasi-coherent sheaf of commutative `𝒪_X`-algebras.

Both degreewise facts are one application each of a theorem of the library.  The pieces are
`v_* v^* A_n` **by `rfl`** (`…pushforwardPullbackGradedAlgebra_piece`), the inverse image of a
quasi-coherent module is quasi-coherent ([Stacks Project, Tag 01BG], at the ringed-space spelling
`AlgebraicGeometry.SheafOfModules.modulePullback_isQuasicoherent`), and the direct image along an
affine morphism of a quasi-coherent module is quasi-coherent
(`DCAG.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom`), a closed
immersion being affine.

## Main results

* `DCAG.AmpleThickeningDevissage.isQuasicoherent_pushforwardPullbackGradedAlgebra_piece`:
  **`v_* v^* A_n` is quasi-coherent** whenever `A_n` is, for a closed immersion.
* `isQuasicoherent_gradedAlgebraSheaf_pushforwardPullback_symmetricAlgebra`
  (in the namespace `DCAG.AmpleThickeningDevissage`): the same at `A = Sym(L)`, where the
  degreewise quasi-coherence and the vanishing in negative degrees are theorems
  (`AlgebraicGeometry.Scheme.Modules.isQuasicoherent_symmetricAlgebra_piece` and
  `AlgebraicGeometry.Scheme.Modules.isZero_symmetricAlgebra_piece`) rather than hypotheses.

## Implementation notes

**The two spellings of pushforward and pullback are one.**  The homogeneous pieces of
`pushforwardPullbackGradedAlgebra` are written with
`RingedSpaceModuleAdjunction.pushforwardFunctor` and `…pullbackFunctor` at
`v.toLRSHom.toShHom`, while the quasi-coherence and additivity instances that apply are registered
for Mathlib's `AlgebraicGeometry.Scheme.Modules.pushforward` and `…pullback`.  The two are
definitionally equal (`DCAG.ProjectionFormula.modulePushforward_eq_schemePushforward`,
`DCAG.ProjectionFormula.modulePullback_eq_schemePullback`, both `rfl`), so no transport is
needed; but `AlgebraicGeometry.Scheme.Modules` is a `def` over `SheafOfModules X.ringCatSheaf`
with its own `Category` instance, so the instances registered at one spelling are invisible to
instance search at the other, exactly as recorded in
`library/SchemeTheory/PropertiesOfSchemes/SubmoduleKernel.lean`.  Everything below therefore names
its instances explicitly and states its conclusion at the `piece` spelling, where the consumers
read it.  In particular `rw [IsZero.iff_id_eq_zero]` is not usable on a goal about
`SheafOfModules X.ringCatSheaf`: that goal is not type-correct at the `implicit` transparency
`rw` builds its motive at.  `CategoryTheory.Functor.map_isZero` at the `Scheme.Modules` spelling
is, and is used instead.

**Quasi-coherence is hypothesized only in the nonnegative degrees.**  That is all the coproduct
over `ℕ` uses, and it is all a symmetric algebra supplies as a theorem; a hypothesis over every
integer degree would have to be discharged, in the negative degrees, from the vanishing of the
piece.

**No `stacks` attribute is attached.**  Nothing here states a clause of a tag at the tag's own
hypotheses: these are [Stacks Project, Tag 01BG] and [Stacks Project, Tag 01S8] applied to one
family of modules, and the attributes for those sit where they are proved.

## References

* [Stacks Project, Tag 09MS](https://stacks.math.columbia.edu/tag/09MS)
* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
* [Stacks Project, Tag 01S8](https://stacks.math.columbia.edu/tag/01S8)
* [Stacks Project, Tag 01CK](https://stacks.math.columbia.edu/tag/01CK)
* [Stacks Project, Tag 01CL](https://stacks.math.columbia.edu/tag/01CL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open RingedSpaceModuleAdjunction DCAG.RingedSpace DCAG.RelativeSpec

universe u

namespace DCAG.AmpleThickeningDevissage

variable {V X : Scheme.{u}} (v : V ⟶ X)
  (A : SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf)

/-- **`v_* v^* A_n` is quasi-coherent** whenever `A_n` is, for a closed immersion of schemes.

The piece is `v_*(v^* A_n)` by `rfl`
(`DCAG.AmpleThickeningDevissage.pushforwardPullbackGradedAlgebra_piece`); the inverse image of a
quasi-coherent module is quasi-coherent by [Stacks Project, Tag 01BG], and the direct image of a
quasi-coherent module along an affine morphism is quasi-coherent, a closed immersion being
affine. -/
theorem isQuasicoherent_pushforwardPullbackGradedAlgebra_piece [IsClosedImmersion v] (n : ℤ)
    (hA : (A.piece n).IsQuasicoherent) :
    ((pushforwardPullbackGradedAlgebra v A).piece n).IsQuasicoherent :=
  @DCAG.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom
    _ _ v ((Scheme.Modules.pullback v).obj (A.piece n)) inferInstance
    (@AlgebraicGeometry.SheafOfModules.modulePullback_isQuasicoherent
      _ _ v.toLRSHom.toShHom (A.piece n) hA)

end DCAG.AmpleThickeningDevissage

end
