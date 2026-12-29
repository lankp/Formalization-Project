/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/SheafyTraceGlobalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import Preliminaries.CohomologyOnSites.DerivedTensor.RelativeCupProduct
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedPullbackOfInternalHom
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormula
public import Preliminaries.Categories.BifunctorProdMap
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionUnconditional
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom

/-!
# The sheafy trace map on global derived Hom

Let `f : X ⟶ Y` be a morphism of schemes along which derived direct image preserves
quasi-coherence of cohomology, let `a` be a right adjoint of
`Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`, and let `L` in `D_QCoh(𝒪_X)` and `K` in `D_QCoh(𝒪_Y)`. The
sheafy trace map of [Stacks, Tag 0B6H],

`Rf_*R𝓗om_{𝒪_X}(L, a(K)) ⟶ R𝓗om_{𝒪_Y}(Rf_*L, K)`,

induces an isomorphism `R Hom_X(L, a(K)) ⟶ R Hom_Y(Rf_*L, K)` of global derived Homs. This is
[Stacks, Tag 0B6I]; this file proves it from the two inputs of [Stacks, Tag 0A9Q] as hypotheses,
and `StacksFrontier/AlgebraicGeometry/Duality/SheafyTraceGlobalHomQcqs.lean` proves those inputs for
a quasi-compact quasi-separated `f` and states the tag there, as
`DCAG.Duality.bijective_comp_sheafyTrace_structureSheaf_of_qcqs`.

The source proves it exactly as follows. Global derived Hom is derived global sections of derived
internal Hom, so by Leray ([Stacks, Tag 0D5W])

`R Hom_X(L, a K) = RΓ(X, R𝓗om_{𝒪_X}(L, a K)) = RΓ(Y, Rf_*R𝓗om_{𝒪_X}(L, a K))`

and `R Hom_Y(Rf_*L, K) = RΓ(Y, R𝓗om_{𝒪_Y}(Rf_*L, K))`; and a morphism `φ` of `D(𝒪_Y)` which the
coherator `DQ_Y` sends to an isomorphism induces an isomorphism on `RΓ(Y, -)`, *because*

`H^n(Y, E) = Ext^n_Y(𝒪_Y, E) = Hom_{D(𝒪_Y)}(𝒪_Y⟦-n⟧, E) = Hom(𝒪_Y⟦-n⟧, DQ_Y(E))`,

the structure sheaf shifted being an object of `D_QCoh(𝒪_Y)`. Both statements below are at that
last reading: the cohomology of a global derived Hom *is* the morphism group it corepresents
([Stacks, Tag 0B6A], [Stacks, Tag 08DK]), and that is the form in which the conclusion of
[Stacks, Tag 0A9Q] is already available here, as
`DCAG.Duality.bijective_comp_sheafyTrace`.

## Main results

* `DCAG.Duality.isQuasicoherent_of_isZero` — a zero sheaf of modules on a scheme is
  quasi-coherent.

## Implementation notes

*The parameters and hypotheses.* The right adjoint `a` and the adjunction `Rf_* ⊣ a` are
parameters, exactly as they are for the trace map itself in
`StacksFrontier/AlgebraicGeometry/Duality/SheafyTrace.lean`; their existence, [Stacks, Tag 0A9E], is
`DCAG.Duality.AnyModel.isLeftAdjoint_quasiCoherentDerivedPushforward_of_qcqs` for a morphism
between quasi-compact quasi-separated schemes, at this model too. The projection formula of
[Stacks, Tag 08EU] and the quasi-coherence of `Lf^*M ⊗^L_{𝒪_X} L` of [Stacks, Tag 08DX] part (1)
are the hypotheses `h08EU` and `hten` of Tag 0A9Q, in the same spellings, here because `f` is
arbitrary; for a quasi-compact quasi-separated `f` the needed instances of both are proved in
`StacksFrontier/AlgebraicGeometry/Duality/SheafyTraceGlobalHomQcqs.lean`.

*What is not plugged in.* Two identifications the source performs silently are not formalized
here. First, the degree-`n` cohomology of a global derived Hom is read as the morphism group
`Hom_{D(𝒪_Y)}(𝒪_Y⟦-n⟧, -)` it corepresents rather than as the cohomology of an object of
`D(Γ(Y, 𝒪_Y))`; the identification is [Stacks, Tag 08DK], available as
`DCAG.SheafOfModules.derivedSheafHomGlobalSectionsEquiv`, but at the derived global sections
of a ringed site rather than at
`DCAG.Cohomology.DerivedSectionsLeray.derivedSectionsOverOpen`, the functor the Leray
isomorphism of [Stacks, Tag 0D5W] is stated at, and the comparison of those two models is not
part of this development. Second, and for the same reason, the left-hand side is read on `Y`
after `Rf_*`, which is where the map of Tag 0B6H lives and is the source's own second expression
for `R Hom_X(L, a K)`; the Leray step identifying it with `RΓ(X, -)` is
`DCAG.Cohomology.DerivedSectionsLeray.isIso_lerayComparison_top`, which is unconditional, but
plugging it in needs the same model comparison.
`DCAG.Duality.bijective_derivedPullbackHom_comp_sheafyTrace` carries out the Hom-level half of
that step: it moves the source to a morphism group on `X`, out of `Lf^*(𝒪_Y⟦-n⟧)`. Identifying
`Lf^*(𝒪_Y⟦-n⟧)` with `𝒪_X⟦-n⟧` is not formalized either; the underived statement is
`DCAG.PullbackAlgebra.pullbackUnitIso`.

## References

* [Stacks Project, Tag 0B6I](https://stacks.math.columbia.edu/tag/0B6I)
* [Stacks Project, Tag 0A9Q](https://stacks.math.columbia.edu/tag/0A9Q)
* [Stacks Project, Tag 0B6H](https://stacks.math.columbia.edu/tag/0B6H)
* [Stacks Project, Tag 0B6A](https://stacks.math.columbia.edu/tag/0B6A)
* [Stacks Project, Tag 08DK](https://stacks.math.columbia.edu/tag/08DK)
* [Stacks Project, Tag 0D5W](https://stacks.math.columbia.edu/tag/0D5W)
* [Stacks Project, Tag 079W](https://stacks.math.columbia.edu/tag/079W)
* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 08DX](https://stacks.math.columbia.edu/tag/08DX)
* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 0CR0](https://stacks.math.columbia.edu/tag/0CR0)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
  Opposite TopologicalSpace
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback derivedAdjunction)
open DCAG.DerivedTensor.RingedSite

namespace DCAG.Duality

universe u

attribute [local instance] HasDerivedCategory.standard

/-! ### The shifted structure sheaf as an object of `D_QCoh` -/

/-- The kernel of a morphism out of a zero object is zero. -/
private theorem isZero_kernel_of_isZero {C : Type*} [Category C] [Abelian C] {A B : C}
    (f : A ⟶ B) (hA : IsZero A) : IsZero (kernel f) := by
  rw [IsZero.iff_id_eq_zero]
  exact (cancel_mono (kernel.ι f)).1 (hA.eq_of_tgt _ _)

/-- A zero sheaf of modules is generated by the empty family of sections. -/
private def generatingSectionsOfIsZero {Y : Scheme.{u}} (M : Y.Modules) (hM : IsZero M) :
    M.GeneratingSections where
  I := PEmpty.{u + 1}
  s i := PEmpty.elim i
  epi := ⟨fun g₁ g₂ _ => hM.eq_of_src g₁ g₂⟩

/-- The free sheaf of modules on the empty family is zero: a morphism out of it is the empty
family of sections, so its identity is zero. -/
private theorem isZero_free_pempty (Y : Scheme.{u}) :
    IsZero (SheafOfModules.free.{u} (R := Y.ringCatSheaf) PEmpty.{u + 1}) := by
  rw [IsZero.iff_id_eq_zero]
  refine (SheafOfModules.freeHomEquiv
    (M := SheafOfModules.free.{u} (R := Y.ringCatSheaf) PEmpty.{u + 1})).injective ?_
  funext i
  exact PEmpty.elim i

/-- A zero sheaf of modules has the empty presentation: no generators and no relations. -/
private def presentationOfIsZero {Y : Scheme.{u}} (M : Y.Modules) (hM : IsZero M) :
    M.Presentation where
  generators := generatingSectionsOfIsZero M hM
  relations := generatingSectionsOfIsZero _
    (isZero_kernel_of_isZero _ (isZero_free_pempty Y))

/-- **A zero sheaf of modules on a scheme is quasi-coherent**, being the cokernel of the identity
of the free sheaf on the empty family. -/
public theorem isQuasicoherent_of_isZero {Y : Scheme.{u}} (M : Y.Modules) (hM : IsZero M) :
    M.IsQuasicoherent :=
  (presentationOfIsZero M hM).isQuasicoherent

end DCAG.Duality

end
