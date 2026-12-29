/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Algebraization/CoherentTripleLength.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.AlgebraicAndFormalGeometry.Algebraization.CoherentTriple
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.IntegralSupport
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import SchemeTheory.Divisors.CoherentPullback.Basic
public import Preliminaries.SheavesOfModules.LocalCohomology.ImprovingCoherentModules.KernelCokernel
public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicSystem.AffineComparison
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.RingTheory.Length
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.IdealPowerMultiple

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.Algebra.Category.Grp.Zero
public import Preliminaries.Tags.StacksAttribute

/-!
# Finiteness of the closed-fibre map of a prepared extension

Let `A` be a Noetherian local ring, `f ∈ A`, and let `T` be a coherent triple for `(A, f)`. A
*prepared extension* of `T` is a coherent `f`-torsion-free module `F'` on `Spec A` together with
an isomorphism with `T.F` over the punctured spectrum, a map to `T.F₀` on the closed fibre, and
the compatibility of the two over the punctured closed fibre.

The map to `T.F₀` on the closed fibre becomes, on global sections and after restriction of
scalars from `A / fA` to `A`, a map of `A`-modules. This file proves that its kernel and its
cokernel have finite length over `A`, which is what makes the Euler characteristic attached to
`T` well defined.

## Implementation notes

The compatibility datum of a prepared extension forces the closed-fibre map to be an isomorphism
over the punctured closed fibre, so its kernel and cokernel are supported at the closed point of
the closed fibre. For a coherent module on the spectrum of a Noetherian local ring, support at
the closed point means that a power of the maximal ideal annihilates the global sections
([Stacks, Tag 01Y9], in the form
`DCAG.AlgebraicGeometry.IrreducibleDevissage.exists_isZero_idealPowSmul`), and a finite module
annihilated by a power of the maximal ideal has finite length. Restriction of scalars from
`A / fA` to `A` preserves finite length because the residue field extension is trivial, by
`IsLocalRing.length_restrictScalars`.

When `f` is a unit the closed fibre is empty and both modules are subsingletons, so the two
statements hold for trivial reasons; that case is separated out because the argument above needs
`f` to lie in the maximal ideal in order to identify the punctured closed fibre with the
punctured spectrum of `A / fA`.

Kernels and cokernels are taken in the category of modules, and transported across the
comparison with the global sections of the sheaf-theoretic kernel and cokernel; this is where
quasi-coherence of the two modules on the closed fibre is used, through
`AlgebraicGeometry.Scheme.Modules.fromTildeΓ` being an isomorphism.

## References

* [Stacks Project, Tag 0F24](https://stacks.math.columbia.edu/tag/0F24)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace DCAG.Algebraization

/-! ### Bridging instances for the scalar action on sections

The sections of a sheaf of modules carry their scalar action over
`X.ringCatSheaf.obj.obj U`, while the sections of the structure sheaf are
`Γ(X, U) = X.presheaf.obj (op U)`; instance search does not cross the `TopCat.Sheaf`
definition that separates the two, nor the two spellings `Γ(M, U)` and `M.val.obj U` of the
sections of `M`. The bridges are the `local` instances of
`library/SchemeTheory/AlgebraicAndFormalGeometry/Completion/IdealPowerQuasicoherent.lean` and of
`library/SchemeTheory/AlgebraicAndFormalGeometry/Completion/Quasicoherent/IdealPowerMultiple.lean`,
re-activated here rather than restated; each is `inferInstanceAs` of the canonical instance at
the other spelling. -/

attribute [local instance] sectionsModuleΓ sectionsModuleΓSheaf sectionsModuleΓPresheaf

/-! ### Sections of a module that vanishes on an open -/

/-- A sheaf of modules that is a zero object has only the zero section over every open. -/
public theorem subsingleton_sections_of_isZero {X : Scheme.{u}} {F : X.Modules}
    (hF : IsZero F) (U : X.Opens) : Subsingleton Γ(F, U) := by
  have hid : (𝟙 F : F ⟶ F) = 0 := (IsZero.iff_id_eq_zero F).mp hF
  have h : ∀ x : Γ(F, U), x = 0 := fun x => by
    simpa using congrArg (fun φ : F ⟶ F => φ.app U x) hid
  exact ⟨fun s t => (h s).trans (h t).symm⟩

/-- A submodule of a sheaf of modules whose associated sheaf is a zero object has no nonzero
sections over any open. -/
public theorem submodule_obj_eq_bot_of_isZero {X : Scheme.{u}} {F : X.Modules}
    (N : F.Submodule) (hN : IsZero N.toSheafOfModules) (V : X.Opens) :
    N.toSubmodule.obj (op V) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
  exact congrArg Subtype.val
    ((subsingleton_sections_of_isZero hN V).elim (⟨x, hx⟩ : Γ(N.toSheafOfModules, V)) 0)

/-! ### Global sections of a coherent module on an affine scheme -/

/-- **The global sections of a coherent module on an affine scheme are a finite module.** -/
public theorem finite_globalSections_of_isCoherent {R : CommRingCat.{u}}
    (M : (Spec R).Modules) (hM : _root_.SheafOfModules.IsCoherent M) :
    Module.Finite R (moduleSpecΓFunctor.obj M) := by
  have : M.IsQuasicoherent := isQuasicoherent_of_isCoherent M
  have : M.IsFiniteType := _root_.SheafOfModules.IsCoherent.isFiniteType
  have hfinite : (tilde (moduleSpecΓFunctor.obj M)).IsFiniteType :=
    DCAG.Coherent.isFiniteType_of_iso_local (asIso M.fromTildeΓ).symm inferInstance
  exact (AlgebraicGeometry.tilde_isFiniteType_iff _).mp hfinite

end DCAG.Algebraization

end
