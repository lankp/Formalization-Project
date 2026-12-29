/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleDegreeCriterion/QuasicoherentIdeal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.ModuleGlobalSections
public import SchemeTheory.CohomologyOfSchemes.AmpleDegreeCriterion.Basic
public import SchemeTheory.MorphismsOfSchemes.ConormalAlgebra.AffineIdentification
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Ampleness from vanishing of `H¹` on quasi-coherent ideal sheaves

[Stacks, Tag 0B5P] asks, of a quasi-compact scheme `X` and an invertible `𝒪_X`-module `𝓛`,
that *every quasi-coherent sheaf of ideals* `ℐ ⊆ 𝒪_X` admit an `n ≥ 1` with
`H¹(X, ℐ ⊗ 𝓛^{⊗ n}) = 0`, and concludes that `𝓛` is ample. This file states the criterion at
that hypothesis and identifies the ideal sheaf of a closed subscheme as a submodule of the
structure sheaf, which is what makes the two readings of "quasi-coherent sheaf of ideals"
interchangeable.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isAmple_of_forall_isZero_h1_quasicoherentIdeal`:
  **[Stacks, Tag 0B5P]**, with its clause (2) read over quasi-coherent submodules of `𝒪_X`.

## The two readings of clause (2), and why they agree

A quasi-coherent sheaf of ideals `ℐ ⊆ 𝒪_X` can be read as a quasi-coherent `𝒪_X`-module
together with a monomorphism into `𝒪_X` — which is the reading below — or as Mathlib's
`AlgebraicGeometry.Scheme.IdealSheafData`, a family of ideals `I(U) ≤ Γ(X, U)` indexed by the
affine opens. The criterion of `AmpleDegreeCriterion.Basic` quantifies over a third thing: over
closed immersions `i : Z ⟶ X`, using `DCAG.ClosedImmersion.idealSheaf i`, the kernel of
`𝒪_X ⟶ i_*𝒪_Z`.

The first two readings are reconciled here. `mem_range_idealSheaf_app_iff` computes the image
of `ℐ_a ⟶ 𝒪_X` on sections over an arbitrary open as the kernel of the map on functions, and
Mathlib's `Scheme.IdealSheafData.ker_subschemeι_app` says that kernel is `I.ideal U` on an
affine open; together they say that `I` and `ℐ_{I.subschemeι}` are the same submodule of
`𝒪_X`, affine open by affine open. That was the one step the implementation notes of
`AmpleDegreeCriterion.Basic` named as missing.

The passage from the first reading to the third — which is what the criterion consumes, and so
what carries the tag — needs no identification at all: the ideal sheaf of a closed immersion
*is* a quasi-coherent submodule of `𝒪_X`, by `DCAG.Conormal.isQuasicoherent_idealSheaf` and
`CategoryTheory.Limits.kernel.ι`, so the tag's clause (2) specialises to the criterion's
hypothesis directly. Clause (2) of the tag quantifies over a *larger* family than the
criterion's hypothesis does, so the statement below is weaker than
`isAmple_of_forall_exists_isZero_h1_idealSheaf` and is the tag's own statement; the converse
passage, from an arbitrary quasi-coherent ideal subsheaf to a closed immersion cutting it out,
is not needed and is not proved here.

## Implementation notes

**The sections of the ideal sheaf are computed through the sectionwise kernel.**
`DCAG.ClosedImmersion.idealSheaf` is a categorical `kernel`; `SheafOfModules.kerObj` is the
sectionwise one, whose inclusion is the inclusion of a submodule by
`SheafOfModules.kerIota_val_app`. `DCAG.Conormal.idealSheafKerObjIso` identifies the two as
cone points of the same limit, and `idealSheafKerObjIso_hom_comp_kerIota` records that the
identification respects the two inclusions into `𝒪_X` — which is what upgrades an isomorphism
of modules into an equality of submodules.

**The spelling of the module argument is the one `DCAG.ClosedImmersion.idealSheaf` produces**,
namely over `structureSheafRing X.toRingedSpace`. Binding it there rather
than at `structureSheafRing X.toRingedSpace` is
  forced: at the latter spelling
`CategoryTheory.Limits.kernel.ι` does not elaborate, because `HasZeroMorphisms` is not found
for that category, and the instantiation of the hypothesis at a closed immersion would have to
cross the gap in a `Hom` type rather than at an argument position.

**Quasi-coherence crosses only at argument positions.**
`DCAG.Conormal.isQuasicoherent_idealSheaf` is stated over `C.ringCatSheaf`, and
`AlgebraicGeometry.tensorSheaf_isQuasicoherent` over
  `structureSheafRing`; neither is found by instance
search from the other's spelling, so both are supplied by name with their arguments explicit.

**The affine satisfiability witness needs [Stacks, Tag 01XB] at a second spelling.** Serre
vanishing is available as `DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen`, about
`Hgroup`; the criterion's hypothesis is about `(moduleGlobalSections X).rightDerived 1`. The
crossing is `DCAG.Cohomology.Affine.isZero_rightDerived_evaluation_of_isZero_Hgroup`, applied
at the top open with `R` the `structureSheafRing` spelling of the structure sheaf.

## References

* [Stacks Project, Tag 0B5P](https://stacks.math.columbia.edu/tag/0B5P)
* [Stacks Project, Tag 01CE](https://stacks.math.columbia.edu/tag/01CE)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Invertible (tensorPower tensorPower_isInvertible)

open RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- **[Stacks, Tag 0B5P].** Let `X` be a quasi-compact scheme and `𝓛` an invertible
`𝒪_X`-module. If every quasi-coherent submodule `𝒥 ⊆ 𝒪_X` admits an `n ≥ 1` with
`H¹(X, 𝒥 ⊗ 𝓛^{⊗ n}) = 0`, then `𝓛` is ample.

The hypothesis is clause (2) of the tag: a quasi-coherent sheaf of ideals is a quasi-coherent
`𝒪_X`-module with a monomorphism into `𝒪_X`. It is specialised at the ideal sheaf of a closed
immersion, which is such a submodule — quasi-coherent by
`DCAG.Conormal.isQuasicoherent_idealSheaf` and included in `𝒪_X` by `kernel.ι` — and the
criterion `isAmple_of_forall_exists_isZero_h1_idealSheaf` then concludes. -/
@[stacks 0B5P, ega "III 2.6.1" "c) => a), absolute"]
public theorem isAmple_of_forall_isZero_h1_quasicoherentIdeal {X : Scheme.{u}} [CompactSpace X]
    (L : X.Modules)
    [hL : AlgebraicGeometry.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    (hvan : ∀ (J : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
      (ι : J ⟶ SheafOfModules.unit (structureSheafRing X.toRingedSpace)), Mono ι →
      J.IsQuasicoherent → ∃ n : ℕ, 1 ≤ n ∧
        IsZero (((moduleGlobalSections X).rightDerived 1).obj
          ((((DCAG.SheafOfModules.Tensor.sheafTensor
              ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj (J)).obj
            ((tensorPower X.toRingedSpace.presheaf
              (structureSheafRing X.toRingedSpace).property L (n : ℤ))))))) :
    IsAmple X L :=
  isAmple_of_forall_exists_isZero_h1_idealSheaf L
    (fun {Z} i hi => hvan _ (kernel.ι _) inferInstance
      (@DCAG.Conormal.isQuasicoherent_idealSheaf Z X i hi))

end AlgebraicGeometry.Scheme.Modules

end
