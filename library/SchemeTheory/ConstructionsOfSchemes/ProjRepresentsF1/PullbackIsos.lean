/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjRepresentsF1/PullbackIsos.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.Statement
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-!
# The pullback comparison on tensor algebras, constructed

`DCAG.AlgebraicGeometry.ProjRepresentsF1.TensorAlgebraPullbackIsos` is taken as a hypothesis
by the statement of Tag 01O4 in
`StacksFrontier.AlgebraicGeometry.ProjRepresentsF1.Representation`. This file constructs one,
so that hypothesis is no longer a hypothesis: `tensorAlgebraPullbackIsos` is a term of that
type for an arbitrary choice of tensor algebras.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjRepresentsF1.pullbackTensorSchemeIso`: Stacks 01CD read at the
  scheme spelling — for `g : T' ⟶ T` and sheaves of modules `M`, `N` on `T`,
  `g^*(M ⊗ N) ≅ g^*M ⊗ g^*N`, where the tensor product is the one
  `SheafOfModules.tensorPower` is built from and the pullback is
  `AlgebraicGeometry.Scheme.Modules.pullback`.

## Implementation notes

**Stacks 01CD needs no bridge to reach the scheme spelling.**
`DCAG.PullbackTensorIso.pullbackTensorIso` is stated for a morphism of ringed
spaces, with the pullback `RingedSpaceModuleAdjunction.modulePullback` and the tensor product
`DCAG.RingedSpace.tensorSheaf`. Both of those unfold to exactly what the scheme spelling
uses: `modulePullback f` is `CategoryTheory.SheafOfModules.pullback (structureSheafHom f)` and
`AlgebraicGeometry.Scheme.Modules.pullback g` is `SheafOfModules.pullback g.toRingCatSheafHom`,
with the same structure-sheaf morphism; and `DCAG.RingedSpace.tensorSheaf` is literally
`DCAG.SheafOfModules.Tensor.sheafTensor`, which is what `SheafOfModules.tensorPower` iterates.
So `pullbackTensorSchemeIso` is one component of that bifunctor isomorphism, applied to
the ringed-space morphism underlying `g`, with no transport and no comparison lemma.

**The hypothesis is pure data, with no coherence, and that is why this is short.**
`TensorAlgebraPullbackIsos` asks only for an isomorphism in each degree: no multiplicativity,
no unitality, no compatibility with the generator. So the three degree ranges can be settled
independently — negative degrees because both sides are zero objects, degree zero by the
pullback of the structure sheaf, and the rest by induction on the tensor power.

**The pullback of the structure sheaf is taken from the library.**
`AlgebraicGeometry.Scheme.Modules.pullbackUnitIso` is Mathlib's comparison
`CategoryTheory.SheafOfModules.pullbackObjUnitToUnit`, which is an isomorphism because the
inverse-image functor on opens of a morphism of schemes is final, and it is stated there at the
scheme spelling. So degree zero of `pullbackTensorPowerIso` is that isomorphism itself: the
degree-zero tensor power is the structure sheaf as a module over itself, which is what
`AlgebraicGeometry.Scheme.unitModule` names.

**No `rw` on a morphism of sheaves of modules appears here**, as in the rest of this
directory; the degree transport in `tensorAlgebraPullbackIsos` is
`CategoryTheory.eqToIso` of a `congrArg`, which is term-level.

## Not done here

This removes one of the two hypotheses from Tag 01O4's statement. The other,
`DCAG.AlgebraicGeometry.ProjRepresentsF1.TensorAlgebras`, is supplied at a canonical value by
`DCAG.AlgebraicGeometry.ProjRepresentsF1.canonicalTensorAlgebras`, built from
`SheafOfModules.algebras`; `DCAG.AlgebraicGeometry.ProjRepresentsF1.F1RepresentationOf` is the
resulting type, depending on the graded algebra alone.
`DCAG.AlgebraicGeometry.ProjRepresentsF1.Representation` still takes
`TensorAlgebraPullbackIsos` as a parameter; de-parameterising it would change the signature of
`F1Representation`, so the construction is supplied here instead, to be passed in.

**No project tag is attached.** The label `01O4 "represents_f1"` covers four assertions, and
the fourth — the construction of an
`DCAG.AlgebraicGeometry.ProjRepresentsF1.F1Representation` — is not here. Nothing in this
file is a clause of Tag 01O4; it is Tag 01CD put to work.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CI](https://stacks.math.columbia.edu/tag/01CI)
* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjTwists

namespace DCAG.AlgebraicGeometry.ProjRepresentsF1

universe u

variable {T T' : Scheme.{u}} (g : T' ⟶ T)

/-! ### Stacks 01CD at the scheme spelling -/

/-- **Stacks 01CD, at the scheme spelling.** Pullback along a morphism of schemes commutes
with the tensor product of sheaves of modules.

This is one component of the isomorphism of bifunctors
`DCAG.PullbackTensorIso.pullbackTensorIso`, applied to the morphism of ringed spaces
underlying `g`. No transport is involved: see the implementation notes. -/
public def pullbackTensorSchemeIso (M N : T.Modules) :
    (Scheme.Modules.pullback g).obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨(T).presheaf, (T).IsSheaf⟩).obj M).obj N) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨(T').presheaf, (T').IsSheaf⟩).obj ((Scheme.Modules.pullback g).obj M)).obj
        ((Scheme.Modules.pullback g).obj N) :=
  (DCAG.PullbackTensorIso.pullbackTensorIso g.toLRSHom.toShHom).app (M, N)

end DCAG.AlgebraicGeometry.ProjRepresentsF1

end
