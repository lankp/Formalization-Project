/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/CoherentAdicSystem/Cokernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealPowerAnnihilation
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import SchemeTheory.PropertiesOfSchemes.SubmoduleCompleteLattice
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientMap
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFunctor.Adjunction
public import Preliminaries.SheavesOfModules.LocalCohomology.ImprovingCoherentModules.KernelCokernel
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.LocalSections

/-!
# Cokernels of coherent adic systems

Let `X` be a scheme, `ℐ` a quasi-coherent ideal sheaf on `X`, and `f : (F_n) ⟶ (G_n)` a morphism
of coherent adic systems along `ℐ`. Forming the cokernel at each level produces an inverse system
`(C_n)` which is again a coherent adic system, and which is the cokernel of `f` in the category
`Coh(X, ℐ)`. This is the half of [Stacks, Tag 087X] which needs no finiteness hypothesis; it is
also the input to the exactness statements of [Stacks, Tag 087Y], because the cokernel formed in
`Coh(X, ℐ)` is computed levelwise and may therefore be analysed one term at a time.

Each of the three clauses of `DCAG.Coherent.IsCoherentAdicSystem` is verified for `(C_n)`
separately.

* Coherence: `C_n` is the cokernel of `F_n ⟶ G_n`, since colimits in a functor category are
  computed levelwise, and coherent modules on a ringed space are closed under cokernels.
* Annihilation by `ℐ ⁿ⁺¹`: the projection `G_n ⟶ C_n` is an epimorphism of quasi-coherent modules,
  hence surjective on the sections over an affine open `U`, so every section of `C_n` over `U` is
  the image of one of `G_n`, which `ℐ(U) ⁿ⁺¹` already kills.
* The transition `C_{n+1} ⟶ C_n` is the quotient by `ℐ ⁿ⁺¹ C_{n+1}`: it kills that subsheaf by the
  same lifting argument, and a morphism `C_{n+1} ⟶ T` killing `ℐ ⁿ⁺¹ C_{n+1}` descends uniquely,
  first along `G_{n+1} ⟶ G_{n+1} / ℐ ⁿ⁺¹ G_{n+1} ≅ G_n` and then along `G_n ⟶ C_n`, the second
  step being available because the composite `F_n ⟶ G_n ⟶ T` vanishes after the epimorphism
  `F_{n+1} ⟶ F_n`.

Finally the inclusion of `Coh(X, ℐ)` into all inverse systems *creates* the cokernel of `f`, which
is what makes the cokernel in `Coh(X, ℐ)` exist, be preserved by the inclusion, and be the
levelwise one.

## Main definitions

* `DCAG.Coherent.cokernelObjIso` — the identification of the value at `n` of the cokernel of a
  morphism of inverse systems with the cokernel of its `n`-th component.

## Main results

* `DCAG.Coherent.idealPowerMultiple_ι_comp_eq_zero_of_app_smul` and
  `DCAG.Coherent.app_smul_eq_zero_of_idealPowerMultiple_ι_comp_eq_zero` — the two directions of
  the affine-local criterion for a morphism to annihilate `ℐ ⁿ M`.

## Implementation notes

The system is indexed by `ℕᵒᵖ` and is zero-indexed: term `n` represents the Stacks source's
`F_{n+1}`, which is why the annihilating exponent at `n` is `n + 1`.

Zero morphisms out of a subsheaf are written `(0 : _ ⟶ N)`. The inclusion
`SheafOfModules.Submodule.ι` is typed at `SheafOfModules X.ringCatSheaf`, the other of the two
presentations of the category of `𝒪_X`-modules, and the numeral `0` is not elaborated at that
spelling unless its target is left to be found by unification with the composite.

For the same reason the composites that mix a submodule inclusion with a morphism of `X.Modules`
are manipulated in term mode, with `congrArg` and `Category.assoc`, rather than by `rw`: the
hom types produced by `SheafOfModules.Submodule.ι` and by `CategoryTheory.Functor.map` resolve
`X.ringCatSheaf` through different but definitionally equal spellings of its type, so a rewrite
motive built from one is not type-correct at the transparency `rw` uses, while `Eq.trans` and
`congrArg` need only the definitional equality.
`DCAG.Coherent.map_succ_comp_quotientIso_inv` exists so that the descent lemmas can be stated
and proved without ever reassociating such a composite.

Each transition map of the levelwise cokernel is an epimorphism, so
`CategoryTheory.Limits.CokernelCofork.IsColimit.ofπ'` is used for
`DCAG.Coherent.cokernelMapSuccIsColimit`: only the factorization has to be produced, and
uniqueness is free.

The existence and the preservation of the cokernel in `Coh(X, ℐ)` both come from
`DCAG.Coherent.createsColimitParallelPairι`, which is
`CategoryTheory.Limits.createsColimitFullSubcategoryInclusion'` applied to the levelwise cokernel
cofork. Phrasing it as a created colimit avoids having to know in advance that
`DCAG.Coherent.IsCoherentAdicSystem` is closed under isomorphisms.

The coherence universe is written explicitly as `SheafOfModules.IsCoherent.{u}`, as in
`DCAG.Coherent.IsCoherentAdicSystem` itself, and the coherence predicate is spelled
`_root_.SheafOfModules.IsCoherent` because inside the `DCAG` namespace the unqualified name
resolves to `DCAG.SheafOfModules.IsCoherent`, a different constant.

## References

* [Stacks Project, Tag 087X](https://stacks.math.columbia.edu/tag/087X)
* [Stacks Project, Tag 087Y](https://stacks.math.columbia.edu/tag/087Y)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Algebraization

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Coherent

/-! ### Morphisms annihilating an ideal-power multiple -/

section Annihilation

variable {X : Scheme.{u}} (I : X.IdealSheafData) (n : ℕ) {M N : X.Modules}

/-- A morphism of sheaves of modules annihilates the subsheaf `ℐ ⁿ M` as soon as it annihilates
every section `a • y` with `a` a section of `ℐ ⁿ` and `y` a section of `M` over an affine open. -/
public theorem idealPowerMultiple_ι_comp_eq_zero_of_app_smul (g : M ⟶ N)
    (h : ∀ U : X.affineOpens, ∀ a ∈ I.ideal U ^ n, ∀ y : Γ(M, U), g.app U.1 (a • y) = 0) :
    (idealPowerMultiple I n M).ι ≫ g = (0 : _ ⟶ N) := by
  have hker : idealPowerMultiple I n M ≤ kernelSubmodule g := by
    refine (idealPowerMultiple_le_iff I n M _).2 fun U => ?_
    rw [kernelSubmodule_toSubmodule_obj]
    exact Submodule.smul_le.2 fun a ha y _ => h U a ha y
  refine Scheme.Modules.hom_ext _ _ fun V => ?_
  ext x
  have hx := hker (op V) x.property
  rw [kernelSubmodule_toSubmodule_obj] at hx
  exact hx

end Annihilation

/-! ### Levelwise cokernels of inverse systems -/

section Levelwise

variable {X : Scheme.{u}} {F G : ℕᵒᵖ ⥤ X.Modules}

/-- The value at an index of the cokernel of a morphism of inverse systems is the cokernel of its
component there: colimits in a functor category are computed levelwise. -/
public def cokernelObjIso (f : F ⟶ G) (n : ℕᵒᵖ) :
    (cokernel f).obj n ≅ cokernel (f.app n) :=
  PreservesCokernel.iso ((evaluation ℕᵒᵖ X.Modules).obj n) f

/-- Under `cokernelObjIso`, the component of the projection onto the cokernel is the projection
onto the cokernel of the component. -/
public theorem app_comp_cokernelObjIso_hom (f : F ⟶ G) (n : ℕᵒᵖ) :
    (cokernel.π f).app n ≫ (cokernelObjIso f n).hom = cokernel.π (f.app n) :=
  PreservesCokernel.π_iso_hom ((evaluation ℕᵒᵖ X.Modules).obj n) f

/-- Every component of the projection onto a levelwise cokernel is an epimorphism. -/
public instance epi_cokernel_π_app (f : F ⟶ G) (n : ℕᵒᵖ) : Epi ((cokernel.π f).app n) := by
  have h : cokernel.π (f.app n) ≫ (cokernelObjIso f n).inv = (cokernel.π f).app n := by
    rw [← app_comp_cokernelObjIso_hom f n, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← h]
  infer_instance

end Levelwise

end DCAG.Coherent

end
