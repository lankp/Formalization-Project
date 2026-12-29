/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/DerivedStalkPseudoCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.PerfectBoundedCoherent
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.GenericFreeNeighbourhood
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType

/-!
# The derived stalk of a perfect complex is pseudo-coherent

Let `X` be a Noetherian scheme, `x` a point of `X` and `K` a perfect object of the derived
category of `𝒪_X`-modules. Then the derived stalk of `K` at `x`, the image of `K` under the
functor induced on derived categories by the exact functor
`AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x`, is a pseudo-coherent object of
the derived category of modules over the stalk of the sheaf of rings at `x`.

## Main results

* `DCAG.AlgebraicGeometry.DerivedStalk.module_finite_stalkFunctor_obj_of_isCoherent`: the stalk
  at `x` of a coherent sheaf of `𝒪_X`-modules is a finite module over the stalk of the sheaf of
  rings at `x`.

## Implementation notes

Over a Noetherian ring, pseudo-coherence of an object of the derived category of modules is
cohomological: it says that the cohomology vanishes in all sufficiently large degrees and that
every cohomology module is finite. That is [Stacks, Tag 066E], in the library
`DCAG.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology`. Both halves are
therefore checked on the cohomology of the derived stalk, and the stalk functor is exact, so
`CategoryTheory.Functor.mapDerivedCategoryHomologyIso` identifies that cohomology with the stalk
of the cohomology of `K`. The two inputs then come from [Stacks, Tag 0FXU]: `K` has bounded
cohomology, and every cohomology sheaf of `K` is coherent.

The stalk at `x` of a coherent sheaf of modules is a finite module over the stalk ring because a
coherent sheaf is of finite type, and the germs of a finite family of local generators span the
stalk — `SheafOfModules.finite_stalk`. That statement is over the `CommRingCat`-valued stalk
`𝒪_{X,x}`, while the stalk functor on sheaves of modules takes its values in modules over the
`RingCat`-valued stalk; the two are two filtered colimits in two different categories, and
finiteness is carried from one to the other along the comparison ring isomorphism
`SemilinearStalk.commStalkRingEquiv`, which matches the two scalar actions.

Noetherianness of the `RingCat`-valued stalk is taken as a typeclass hypothesis rather than
synthesized: the instance available in the library is keyed on another spelling of the structure
sheaf, and importing it here changes which `Ring` structure instance search puts on the stalk,
which breaks the module instances the stalk functor produces.

## References

* [Stacks Project, Tag 066E](https://stacks.math.columbia.edu/tag/066E)
* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
* [Stacks Project, Tag 0FXU](https://stacks.math.columbia.edu/tag/0FXU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.PseudoCoherence

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.AlgebraicGeometry.DerivedStalk

/-- The stalk at `x` of a coherent sheaf of `𝒪_X`-modules is a finite module over the
`RingCat`-valued stalk of the sheaf of rings at `x`, the ring the stalk functor on sheaves of
modules takes its values over. -/
theorem module_finite_stalkFunctor_obj_of_isCoherent (X : Scheme.{u})
    (F : SheafOfModules.{u} X.ringCatSheaf) (hF : F.IsCoherent) (x : X) :
    Module.Finite (ToType (TopCat.Presheaf.stalk (C := RingCat.{u}) X.ringCatSheaf.obj x))
      ((SheafOfModules.stalkFunctor X.ringCatSheaf x).obj F) := by
  have : F.IsFiniteType := hF.isFiniteType
  let _ : Module (ToType (X.presheaf.stalk x))
      ((SheafOfModules.stalkFunctor X.ringCatSheaf x).obj F) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  exact IrreducibleDevissage.module_finite_of_ringEquiv
    (SemilinearStalk.commStalkRingEquiv X.presheaf x)
    (fun a m => SemilinearStalk.comm_smul_eq X.presheaf x F.val a m)
    (SheafOfModules.finite_stalk X.sheaf F x)

end DCAG.AlgebraicGeometry.DerivedStalk

end
