/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperCohomologyFinite/RingBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.Basic

/-!
# [Stacks, Tag 02O6] over an arbitrary ring base

[Stacks, Tag 02O6] is stated over a Noetherian **ring**: for `A` Noetherian,
`f : X ⟶ Spec A` proper and `F` coherent, each `Hⁱ(X, F)` is a finite `A`-module, the
`A`-action being the one obtained by restricting scalars along `A ≅ Γ(Spec A, ⊤) → Γ(X, ⊤)`.

`library/SchemeTheory/CohomologyOfSchemes/ProperCohomologyFinite/Basic.lean` proves the mathematical
content of the tag — finiteness of `Hⁿ(X, F)` is coherence of `Rⁿ f_* F` — but states it over
`Γ(S, ⊤)` for an affine base scheme `S`, which is the spelling [Stacks, Tag 01XK] lands in and
needs no transport. The move to a ring base was made there only for a **field**, inside
`AlgebraicGeometry.cohomologyOverField`. This file makes it for an arbitrary commutative ring,
so that the tag's own statement is available as a term.

The transport is in both directions and neither needs Noetherianness, properness or coherence:

* `A`-finiteness **from** `Γ(Spec A, ⊤)`-finiteness, because `A ≅ Γ(Spec A, ⊤)` is in particular
  a surjective ring map (`moduleFinite_compHom_of_surjective`, already in `Basic.lean`);
* `Γ(Spec A, ⊤)`-finiteness **from** `A`-finiteness, because a module finite over a ring acting
  through another is finite over that other ring — `moduleFinite_of_compHom` below, which needs
  no surjectivity at all and is the sharper of the two.

## Main results

* `DCAG.AlgebraicGeometry.ProperCohomologyFinite.moduleFinite_of_compHom`: a module finite
  over `R` for the action obtained from `ψ : R →+* A` is finite over `A`.
* `…ProperCohomologyFinite.isCoherent_rightDerived_of_moduleFinite_cohomology_ringBase` and
  `…ProperCohomologyFinite.moduleFinite_cohomology_ringBase_iff_isCoherent`: the converse and the
  equivalence, over a Noetherian ring. **So [Stacks, Tag 02O6] at a ring base and the affine case
  of [Stacks, Tag 02O5] at that base are the same statement**, which together with
  `…ProperCohomologyFinite.forall_isCoherent_rightDerivedPlus_iff_forall_moduleFinite_cohomology`
  says that nothing is gained by attacking the tag in this spelling rather than that one.

## Implementation notes

**No `@[stacks 02O6]` attribute is attached to anything here.** The conditional statements carry
coherence (or finiteness of type) of `Rⁿ f_* F` as a hypothesis, which is [Stacks, Tag 02O5] and
is not in the library for a general proper morphism; the unconditional ones replace the tag's
`IsProper f` by the strictly stronger `IsFinite f`. Withholding the attribute is the point: the
equivalence below shows that this spelling of the tag is exactly as hard as the other, so an
attribute here would assert something no declaration in the library proves.

Two indexings of the right derived functor are in use. [Stacks, Tag 02O6]'s `Hⁱ` and
`ProperCohomologyFinite/Basic.lean` use `CategoryTheory.Functor.rightDerived` (indexed by `ℕ`);
the tagged statements and the dévissage development use `CategoryTheory.Functor.rightDerivedPlus`
(indexed by `ℤ`). `DCAG.DerivedIndexing.rightDerivedIso` compares them, and the `…Plus…`
variants below are the `ℕ`-indexed ones transported along it.

## References

* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
* [Stacks Project, Tag 02O5](https://stacks.math.columbia.edu/tag/02O5)
* [Stacks Project, Tag 01XK](https://stacks.math.columbia.edu/tag/01XK)
* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 01Y6](https://stacks.math.columbia.edu/tag/01Y6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.CoherentTFAE
open DCAG.AlgebraicGeometry.FiniteDirectImageCoherent
open DCAG.Cohomology.AffineBase

universe u

namespace DCAG.AlgebraicGeometry.ProperCohomologyFinite

attribute [local instance] HasDerivedCategory.standard

/-! ### Transport of finiteness along an arbitrary ring map -/

/-- **A module finite over `R` for an action factored through `ψ : R →+* A` is finite over `A`.**
No surjectivity is needed: `R` acts through `A`, so an `R`-spanning set spans over `A`.

This is the mirror of `moduleFinite_compHom_of_surjective`, which goes the other way and does
need surjectivity. -/
theorem moduleFinite_of_compHom {R A : Type u} [CommRing R] [CommRing A] (ψ : R →+* A)
    (M : Type u) [AddCommGroup M] [Module A M]
    (h : @Module.Finite R M _ _ (Module.compHom M ψ)) : Module.Finite A M := by
  let _ : Module R M := Module.compHom M ψ
  let _ : Algebra R A := ψ.toAlgebra
  have : IsScalarTower R A M := ⟨fun x a m => by
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    exact mul_smul (ψ x) a m⟩
  have := h
  exact Module.Finite.of_restrictScalars_finite R A M

/-! ### [Stacks, Tag 02O6] over a ring base -/

variable (A : Type u) [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.QuasiSeparated f]

/-- **The converse**, over a Noetherian ring: finiteness of `Hⁿ(X, F)` as an `A`-module makes
`Rⁿ f_* F` coherent.

`A`-finiteness is pushed to `Γ(Spec A, ⊤)`-finiteness by `moduleFinite_of_compHom` and
`isCoherent_of_moduleFinite_cohomology` concludes; `Spec A` is locally Noetherian because `A`
is. -/
theorem isCoherent_rightDerived_of_moduleFinite_cohomology_ringBase [IsNoetherianRing A]
    (F : X.Modules) [F.IsQuasicoherent] (n : ℕ)
    (h : Module.Finite A
      ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom).obj
        (((moduleGlobalSections X).rightDerived n).obj F))) :
    (((Scheme.Modules.pushforward f).rightDerived n).obj F).IsCoherent :=
  isCoherent_of_moduleFinite_cohomology f F n
    (moduleFinite_of_compHom (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
      ((ModuleCat.restrictScalars f.appTop.hom).obj
        (((moduleGlobalSections X).rightDerived n).obj F)) h)

end DCAG.AlgebraicGeometry.ProperCohomologyFinite

end
