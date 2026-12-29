/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Koszul/Sheaf/CoordinateContraction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.FreePowerSheafify
public import Preliminaries.SheavesOfModules.Anticommutation
public import Preliminaries.SheavesOfModules.FreeBasis

/-!
# Contraction by a coordinate functional of a finite free sheaf of modules

Let `O♯` be a sheaf of commutative rings on a site and let `(O♯)^ι` be the free sheaf of
`O♯`-modules on a finite index type `ι`. Each index `j : ι` gives a coordinate functional on
`(O♯)^ι`, the `j`-th projection, and contraction by it is a degree `-1` endomorphism

`δⱼ : ⋀^{n+1}((O♯)^ι) ⟶ ⋀ⁿ((O♯)^ι)`

of the exterior algebra. This file constructs the `δⱼ` and records the two identities they
satisfy: they anticommute with one another, and they anticommute with the Koszul differential of
any functional whatsoever.

Nothing new is needed for either. The coordinate functional is an instance of
`PresheafOfModules.ExteriorFunctional`, whose `dual` is the coordinate form of the natural basis
`DCAG.SheafOfModules.freeCoordBasis` of the sections of a finite free sheaf and whose
naturality is that basis being carried to itself by restriction
(`DCAG.SheafOfModules.freeCoordBasis_map`); so `δⱼ` is `SheafOfModules.koszulD` of Stacks tag
062K at that functional, and both identities are
`SheafOfModules.koszulD_comp_koszulD_comm`. In particular `δⱼ` *is* a Koszul differential — the
one of the sequence `(0, …, 0, 1, 0, …, 0)` — which is why it inherits the whole API of
`Preliminaries.SheavesOfModules.SheafifiedDifferential`, including the graded Leibniz
rule.

## Main definitions

* `DCAG.SheafOfModules.coordExteriorFunctional`: **the `j`-th coordinate functional of the free
  sheaf of modules on a finite index type.**

## Main results

* `DCAG.SheafOfModules.coordExteriorFunctional_dual_apply`: the functional reads off the `j`-th
  coordinate of a local section.

## Implementation notes

**Why the coordinate functional is built from a basis rather than from the projection morphism.**
The `j`-th coordinate of a local section of the free sheaf is `DCAG.SheafOfModules.freeCoord`,
which is the projection morphism `DCAG.SheafOfModules.freeProj j` evaluated on sections; it
would therefore seem to give the functional directly. It does not, because its target is the
sections of `SheafOfModules.unit`, which are the ring of sections only after unfolding `unit`, and
instance search does not unfold it — the obstruction recorded in the implementation notes of
`Preliminaries.SheavesOfModules.Differential`, which is also why
`PresheafOfModules.ExteriorFunctional` bundles a `Module.Dual` rather than a morphism into the
unit. The coordinate form of `DCAG.SheafOfModules.freeCoordBasis` is a `Module.Dual` on the
nose, and `DCAG.SheafOfModules.freeCoord_freeCoordBasis` identifies it with the projection, so
nothing is lost.

**The base ring sheaf.** `DCAG.SheafOfModules.freeCoordBasis` is stated over
`SheafOfModules.GradedAlgebra.ringSheafOfIsSheaf`, which keeps the ring presheaf in the
syntactic form `O ⋙ forget₂ CommRingCat RingCat` that the sectionwise exterior powers need, while
`SheafOfModules.koszulD` is stated over `CategoryTheory.Sheaf.toRingCat`. The two agree, and the
sheaf property of the latter is what is fed to the former, exactly as in
`DCAG.SheafOfModules.freeSheafBasis`.

**Naturality of the functional is coordinate naturality of a semilinear map.** The restriction map
of the free sheaf is semilinear over the restriction map of the structure sheaf and carries the
`j`-th basis vector to the `j`-th basis vector, so it carries the `j`-th coordinate to the image
of the `j`-th coordinate. That is `Module.Basis.repr_map_of_map_basis`, and the
`ExteriorFunctional` naturality field is its symmetric form.

## References

* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
* [Stacks Project, Tag 062L](https://stacks.math.columbia.edu/tag/062L)
* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf Opposite PresheafOfModules

universe v u w

namespace DCAG.SheafOfModules

open SheafOfModules.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {ι : Type w} [DecidableEq ι] [Finite ι]

/-- **The `j`-th coordinate functional of the free sheaf of modules on a finite index type.**
Over each object it is the `j`-th coordinate form of the natural basis
`DCAG.SheafOfModules.freeCoordBasis` of the sections, and it is compatible with restriction
because that basis is. -/
def coordExteriorFunctional (j : ι) :
    ExteriorFunctional.{v, u, w, w}
      (_root_.SheafOfModules.free (R := toRingCat J Osharp) ι).val where
  dual V := (freeCoordBasis (toRingCat J Osharp).property V).coord j
  naturality {V W} f m :=
    (Module.Basis.repr_map_of_map_basis
      (freeCoordBasis (toRingCat J Osharp).property V)
      (freeCoordBasis (toRingCat J Osharp).property W)
      ((_root_.SheafOfModules.free (R := toRingCat J Osharp) ι).val.restrictₛₗ f)
      (fun i => freeCoordBasis_map (toRingCat J Osharp).property f i) m j).symm

/-- **The `j`-th coordinate functional reads off the `j`-th coordinate of a local section**, the
coordinates being those of `DCAG.SheafOfModules.freeCoordBasis`. -/
theorem coordExteriorFunctional_dual_apply (j : ι) (V : Cᵒᵖ)
    (m : ((_root_.SheafOfModules.free (R := toRingCat J Osharp) ι).val.obj V : Type w)) :
    (coordExteriorFunctional (Osharp := Osharp) j).dual V m =
      (freeCoordBasis (toRingCat J Osharp).property V).repr m j :=
  rfl

end DCAG.SheafOfModules

end
