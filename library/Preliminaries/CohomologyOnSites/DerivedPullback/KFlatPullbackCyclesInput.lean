/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/KFlatPullbackCyclesInput.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.KFlat.CyclesOfAnAcyclicKFlatComplex
public import Preliminaries.CohomologyOnSites.DerivedPullback.KFlatPullbackAlongRingedTopoi
import Preliminaries.Tags.StacksAttribute

/-!
# The cycles input of Tag 0G7E is inhabited

`DCAG.Sheaves.DerivedPullback.KFlatPullback.CyclesIsFlat` is the predicate, on a ringed topos,
  that the cycles of an
acyclic K-flat complex of modules with flat terms are flat.  It is taken as a hypothesis by
`DCAG.Sheaves.DerivedPullback.KFlatPullback.kFlat_pullbackComplex`.  This file proves it,
  unconditionally, for every ringed
topos, so that the hypothesis is no longer a weakening of the statement.

## Main results

* `DCAG.Sheaves.DerivedPullback.KFlatPullback.cyclesIsFlat`: `CyclesIsFlat O` holds for every `O
  : RingedTopos.{v₁, u₁, w₁}`, the three universes independent.

## Implementation notes

There is no mathematics here beyond Tag 0G7C.
`DCAG.SheafOfModules.KFlatCycles.isFlat_kernel_d_of_kFlat_of_acyclic` concludes flatness of
`kernel (K.d n (n + 1))`, whereas `CyclesIsFlat` asks for flatness of `K.cycles n`.  Those two
objects are both limits of `parallelPair (K.d n (n + 1)) 0` — `kernelIsKernel` and
`HomologicalComplex.cyclesIsKernel`, the latter at the index equality
`(ComplexShape.up ℤ).next n = n + 1` — so `IsLimit.conePointUniqueUpToIso` identifies them and
`AlgebraicGeometry.SheafOfModules.IsFlat.of_iso` transports flatness across.  No new
comparison morphism is built.

The K-flatness hypotheses of the two sides already agree: `CyclesIsFlat` is written with
`DCAG.SheafOfModules.KFlat O.O`, Tag 0G7C with
`CochainComplex.KFlatBifunctor.KFlat (DCAG.SheafOfModules.Tensor.sheafTensor O.O)`, and
`DCAG.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor` is `Iff.rfl`, so the hypothesis is passed
  through
unchanged.

**Universes.**  The ringed topos is taken at `RingedTopos.{v₁, u₁, w₁}` with the three
universes independent, inherited from
`DCAG.Sheaves.DerivedPullback.KFlatPullback.CyclesIsFlat` and not chosen here; Tag 0G7C is
stated at the same generality, so no narrowing happens in this file and the cycles input is
available at an `AlgebraicGeometry.RingedTopos.{u, u + 1, u}` — the shape of
`AlgebraicGeometry.Space.smallEtaleRingedTopos`.  `HasSheafify` is the hypothesis
`CyclesIsFlat` carries and `HasWeakSheafify` is what Tag 0G7C asks for; the former implies the
latter.

The transport across the two limit cones is
`DCAG.SheafOfModules.FlatCoproduct.isFlat_of_iso_ofSize` rather than
`AlgebraicGeometry.SheafOfModules.IsFlat.of_iso`: the latter reads flatness off the monoidal
closed structure of `Mod(𝒪)` and so pins the module universe to the site, while the former
reads it off Stacks 05NB and leaves the three universes free.  The two are the same statement
where both apply.

The rest of the file is still written over a `RingedTopos.{u, u, u}`, because
`DCAG.Sheaves.DerivedPullback.KFlatPullback.kFlat_pullbackComplex` and the morphism
`AlgebraicGeometry.RingedToposSiteHom` it takes are, and those narrowings are not this file's
to remove.  What `cyclesIsFlat` no longer does is *add* one.

## References

* [The Stacks Project, Tag 0G7C](https://stacks.math.columbia.edu/tag/0G7C)
* [The Stacks Project, Tag 0G7E](https://stacks.math.columbia.edu/tag/0G7E)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v₁ u₁ w₁ u

namespace DCAG.Sheaves.DerivedPullback.KFlatPullback

/-- **The cycles input of Tag 0G7E holds for every ringed topos.**  This is Tag 0G7C
(`DCAG.SheafOfModules.KFlatCycles.isFlat_kernel_d_of_kFlat_of_acyclic`) transported from
`kernel (M.d n (n + 1))` to `M.cycles n` along the comparison of the two limit cones of
`parallelPair (M.d n (n + 1)) 0`. -/
theorem cyclesIsFlat (O : AlgebraicGeometry.RingedTopos.{v₁, u₁, w₁})
    [O.J.HasSheafCompose (forget₂ CommRingCat.{w₁} RingCat.{w₁})]
    [HasSheafify O.J AddCommGrpCat.{w₁}]
    [O.J.WEqualsLocallyBijective AddCommGrpCat.{w₁}]
    [(DCAG.SheafOfModules.Tensor.sheafTensor O.O).Additive]
    [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor O.O).obj M).Additive]
    [∀ (K₁ K₂ :
        CochainComplex (SheafOfModules.{w₁} (DCAG.SheafOfModules.Tensor.ringSheaf O.O)) ℤ),
      HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor O.O)
        (ComplexShape.up ℤ)] :
    CyclesIsFlat O := by
  intro M hacyclic hK hflat n
  have hker : AlgebraicGeometry.SheafOfModules.IsFlat.{v₁, u₁, w₁, w₁} (O := O.O)
      (kernel (M.d n (n + 1))) :=
    DCAG.SheafOfModules.KFlatCycles.isFlat_kernel_d_of_kFlat_of_acyclic O.O M hK hacyclic hflat n
  exact DCAG.SheafOfModules.FlatCoproduct.isFlat_of_iso_ofSize O.O
    (IsLimit.conePointUniqueUpToIso (kernelIsKernel (M.d n (n + 1)))
      (M.cyclesIsKernel n (n + 1) (by simp))) hker

end DCAG.Sheaves.DerivedPullback.KFlatPullback

end

end
