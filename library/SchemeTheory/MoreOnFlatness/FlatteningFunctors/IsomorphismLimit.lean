/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningFunctors/IsomorphismLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnFlatness.FlatteningFunctors.AffineChartBaseChange
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ModuleDescent.ModuleColimit
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ModuleDescent.LinearMapDescent
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ModuleDescent.SubringDescent

/-!
# The isomorphism condition after base change is limit preserving on affine schemes

Let `u : F ⟶ G` be a homomorphism of quasi-coherent modules on a scheme `X` over `S`, with `F`
of finite type, `G` of finite presentation and `X ⟶ S` quasi-compact. If an inverse system of
affine schemes over `S`, indexed by a cofiltered category, has limit `T`, and if `u` becomes an
isomorphism after base change to `T`, then it already becomes an isomorphism after base change
to one of the stages.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isIso_pullback_comp_map_iff`,
  `AlgebraicGeometry.Scheme.Modules.isIso_pullback_map_iff_of_isIso` and
  `AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_pullback_ι`: invertibility of an inverse
  image along a composition, along an isomorphism, and its locality on an open cover.

## Implementation notes

The argument is that of
`DCAG.Flatness.ModuleMapBaseChangeSituation.exists_isZeroAfterBaseChange_of_isColimit`, whose
affine charts along the limit, their coordinate rings and the filtered colimit of those rings are
reused. On a chart, vanishing of an extension of scalars is replaced by bijectivity of one, so the
descent step is Tag 05LI(4),
`DCAG.FinitePresentation.ColimitDescent.exists_bijective_baseChange_of_isColimit`; this is why
the target is of finite presentation and not merely of finite type. The gluing step is the
locality of invertibility on an open cover.

## References

* [Stacks Project, Tag 05MJ](https://stacks.math.columbia.edu/tag/05MJ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y Z : Scheme.{u}}

/-- **Invertibility of an inverse image along a composition.** The inverse image of a
homomorphism of modules along a composition is an isomorphism exactly when the iterated inverse
image is. -/
theorem isIso_pullback_comp_map_iff (f : X ⟶ Y) (g : Y ⟶ Z) {M N : Z.Modules} (φ : M ⟶ N) :
    IsIso ((Scheme.Modules.pullback (f ≫ g)).map φ) ↔
      IsIso ((Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map φ)) :=
  (NatIso.isIso_map_iff (Scheme.Modules.pullbackComp f g) φ).symm

/-- **Inverse image along an isomorphism detects invertibility.** -/
theorem isIso_pullback_map_iff_of_isIso (f : X ⟶ Y) [IsIso f] {M N : Y.Modules} (φ : M ⟶ N) :
    IsIso ((Scheme.Modules.pullback f).map φ) ↔ IsIso φ := by
  let γ : Scheme.Modules.pullback f ⋙ Scheme.Modules.pullback (inv f) ≅ 𝟭 Y.Modules :=
    Scheme.Modules.pullbackComp (inv f) f ≪≫
      Scheme.Modules.pullbackCongr (IsIso.inv_hom_id f) ≪≫ Scheme.Modules.pullbackId Y
  refine ⟨fun h => ?_, fun h => Functor.map_isIso (Scheme.Modules.pullback f) φ⟩
  exact (NatIso.isIso_map_iff γ φ).1
    (Functor.map_isIso (Scheme.Modules.pullback (inv f)) ((Scheme.Modules.pullback f).map φ))

/-- **Invertibility of a homomorphism of modules is local, in inverse-image form.** A
homomorphism of sheaves of modules whose inverse image along the inclusion of each member of an
open cover is an isomorphism is itself an isomorphism. -/
theorem isIso_of_isIso_pullback_ι {M N : X.Modules} {ι : Type*} (U : ι → X.Opens)
    (hU : iSup U = ⊤) (φ : M ⟶ N)
    (hlocal : ∀ i, IsIso ((Scheme.Modules.pullback (U i).ι).map φ)) : IsIso φ := by
  refine DCAG.AlgebraicGeometry.AffineBaseChange.isIso_of_isIso_restrict φ U
    (TopologicalSpace.IsOpenCover.mk hU) fun i => ?_
  exact (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback (U i).ι) φ).2
    (hlocal i)

end AlgebraicGeometry.Scheme.Modules

end
