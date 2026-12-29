/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/AlgebraizeAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.FormalGeometry.CoherentAdicSystem.Equivalence
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.RestrictOpen
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import SchemeTheory.Descent.QuasiCoherent.Zariski
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import SchemeTheory.Descent.FpqcQuasicoherent
public import SchemeTheory.CohomologyOfSchemes.DerivedPushforward.Basic
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImageQcqs.Qcqs
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFunctor.AffineSections
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import SchemeTheory.AlgebraicAndFormalGeometry.FormalPullback
public import SchemeTheory.CohomologyOfSchemes.FormalGeometry.PowerAnnihilated
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Flat.LimitExactness
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.TensorLimit
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.LeftQuasiInverse
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.UnitIdeal
public import Mathlib
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.FormalGlueingCategory.GlueingDatum
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingCategory.Adjunction
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingComplex.Basic
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingComplex.Exact
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingFlatIsomorphism
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Modules
public import Preliminaries.SheavesOnSpaces.Glueing.Sheaf
public import Preliminaries.SheavesOnSpaces.Glueing.MapGluing
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.BaseChange
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.MainTheorem
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotientBijective
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-!
# Algebraizing a map into a completion on an affine scheme

Let `X` be an affine Noetherian scheme, `I ⊆ Γ(X, ⊤)` an ideal and `𝓘` the quasi-coherent ideal
sheaf it determines. Let `G` be a coherent `𝒪_X`-module and `(F_n)` a coherent adic system along
`𝓘`. This file carries out the affine case of Stacks 0889 part (1): a morphism
`α : (F_n) ⟶ G^∧` into the completion of `G` whose levelwise kernels and cokernels are annihilated
by one power of `𝓘` is the completion of a morphism `a : F ⟶ G` of coherent modules whose kernel
and cokernel are annihilated by a power of `𝓘`, and `a` is unique up to a unique isomorphism.

The statement is reached in two stages. At the level of modules, `α` comes from a map
`ψ : M₀ → Γ(G, ⊤)` of finite `Γ(X, ⊤)`-modules with ideal-power torsion kernel and cokernel,
together with an identification of the completed module of `(F_n)` with the extension of scalars of
`M₀` which is compatible with `α`. At the level of sheaves, `ψ` is realized by a morphism of
coherent modules because global sections are an equivalence onto the finite modules over
`Γ(X, ⊤)`, and the identification is turned into an isomorphism of coherent adic systems by the
equivalence of tag 087W.

The argument is the one of the source. Tag 087W identifies `Coh(X, 𝓘)` with the finite modules
over the `I`-adic completion `A^∧` of `A = Γ(X, ⊤)`, through the inverse limit of global sections,
and tag 0880 identifies the module attached to `G^∧` with the `I`-adic completion of `Γ(G, ⊤)`,
hence with `A^∧ ⊗_A Γ(G, ⊤)`. So `α` becomes an `A^∧`-linear map `φ : M' → A^∧ ⊗_A Γ(G, ⊤)` of
finite `A^∧`-modules, and the hypothesis on `α` becomes that the kernel and cokernel of `φ` are
`I A^∧`-power torsion. Formal glueing, in the form of
`AdicCompletion.exists_finite_descent_of_isIPowerTorsion`, descends such a `φ` to a map of finite
`A`-modules.

Translating the hypothesis is the step which is not a transport, and it is the main content here.
The condition of tag 0888 is *levelwise*: each `Ker(α_k)` and each `Coker(α_k)` is killed by
`𝓘 ^ t`. Over an affine scheme, evaluation at `⊤` is exact on quasi-coherent modules, so this says
that `I ^ t` kills the kernel and the cokernel of each map of global sections `Γ(α_k)`. The
projections of `M'` onto the terms `Γ(F_k, ⊤)` are surjective with kernel `I ^ (k+1) M'`, so
`I ^ t · Ker(φ)` lies in every `I ^ (k+1) M'` and `I ^ t · Coker(φ)` in every
`I ^ (k+1) Coker(φ)`; both modules are finite over the complete ring `A^∧`, hence `I`-adically
Hausdorff, so both intersections vanish. No derived limit and no abelian structure on
`Coh(X, 𝓘)` is used: the hypothesis is consumed exactly in the levelwise form in which tag 0888
states it.

## Implementation notes

The conclusion that is proved about a map `a` of coherent modules is annihilation of the kernel
and the cokernel of `a` itself, formed in the abelian category `X.Modules`, which is what the
source asserts. It is *not* the levelwise condition `IsKernelCokernelAnnihilatedByPower` applied
to the completion of `a`: the cokernel half of that would follow, but the kernel half is the
Artin–Rees comparison of `ψ ⁻¹ (I ^ k N)` with `I ^ k M + Ker ψ`, which is a separate statement.

`AlgebraicGeometry.Scheme.Modules` is a `def` for `SheafOfModules X.ringCatSheaf`, and the two
presentations carry separately declared instances. Every categorical construction below is
therefore given its category explicitly as `(C := X.Modules)`, the coherence of a kernel or a
cokernel is supplied by name rather than by instance search, the bridging `local instance`s for
the module structure on sections are reactivated from
`DCAG.Algebraization.CompletionFunctor.AffineSections`, and the steps that would naturally be
`rw` are `congrArg` chains or `exact`, since a rewrite motive mixing the two presentations is not
type-correct at the transparency `rw` builds it at.

The sections of a module over an open occur in three spellings: `Γ(M, U)`, the value of
`AlgebraicGeometry.SheafOfModules.evaluation`, and the value of the underlying presheaf of modules.
They have the same underlying type and the same scalar action, but
`AlgebraicGeometry.Scheme.Modules.presheaf` and `AlgebraicGeometry.SheafOfModules.evaluation` stand
between them. Rather than relax the transparency of `isDefEq`, the identifications are named:
`DCAG.Algebraization.sectionsEvaluationEquiv` and
`DCAG.Algebraization.evaluationForgetEquiv` are the identity on elements, their naturality is
recorded, and the bridging module instances restate at each spelling the instance Mathlib declares
at the other. A statement whose instances are resolved with the module arguments free then
instantiates at a concrete module without any further instance search, which is what makes the
annihilation hypotheses of `DCAG.Algebraization.isPowerAnnihilated_kernel_cokernel_of_sections`
usable at a module as syntactically involved as `M₀ ~`; this is the role of
`DCAG.Algebraization.smul_top_evaluationKernel_eq_bot`.

The completed module of a coherent adic system is `DCAG.Coherent.completedModuleAsBase`, a
module over `Γ(X, ⊤)`; its action by the completed ring, its finiteness over the completed ring
and the compatibility of the two actions are supplied as `local instance`s, which is what makes
`DCAG.Coherent.finiteCompletionModule_isAdicComplete` applicable to it and hence what makes it
`I`-adically Hausdorff.

The identification of the module attached to `G^∧` with `AdicCompletion I Γ(G, ⊤)` is
`AdicCompletion.quotientSystemLimitEquiv` applied to the system of global sections of `G^∧`: its
terms are the module quotients `Γ(G, ⊤) / I ^ (n+1) Γ(G, ⊤)` by
`DCAG.Algebraization.completionQuotientSectionsEquiv`, compatibly with the transitions. The
ideal appearing there is `𝓘(⊤)` rather than `I`; the two are equal by
`DCAG.Coherent.ofIdealTop_ideal_top`, and the equality is moved across by substituting it in a
reflexivity equivalence rather than by rewriting inside a dependent type. Its naturality is proved
through `DCAG.Algebraization.linearMap_eq_of_comp_of`: two maps out of an adic completion into a
Hausdorff module agree as soon as they agree on the image of the canonical map, which replaces a
chase through the inverse limit by a computation on the canonical projections.

## References

* [Stacks Project, Tag 0889](https://stacks.math.columbia.edu/tag/0889)
* [Stacks Project, Tag 0888](https://stacks.math.columbia.edu/tag/0888)
* [Stacks Project, Tag 087W](https://stacks.math.columbia.edu/tag/087W)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Algebraization

attribute [local instance] DCAG.Coherent.isLocallyNoetherian_of_isNoetherianRing_top

/-! ### Bridging instances across the two presentations of the category of modules

`AlgebraicGeometry.Scheme.Modules` is a `def` for `SheafOfModules X.ringCatSheaf`, so the module
structure on sections declared at one presentation is not found at the other. The bridging
`local instance`s of `DCAG.Algebraization.CompletionFunctor.AffineSections` are reactivated
rather than restated. -/

attribute [local instance] sectionsModuleΓ sectionsModuleΓSheaf sectionsSMulCommClassΓ
  monoSubmoduleι sectionsModuleΓPresheaf sectionsModuleΓSheafPresheaf sectionsModuleΓSheafVal

/-! ### Kernels and cokernels on the global sections of an affine scheme -/

/-- The projection to the cokernel kills the image of a section of the source. -/
private theorem cokernel_π_app_comp_app {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    (U : X.Opens) (x : Γ(M, U)) : (cokernel.π (C := X.Modules) f).app U (f.app U x) = 0 :=
  congrArg (fun g : M ⟶ cokernel (C := X.Modules) f => g.app U x)
    (cokernel.condition (C := X.Modules) f)

/-- **Evaluation at an affine open is exact on quasi-coherent modules.** A section of the target
which dies in the cokernel is in the image: the morphism factors through its image by an
epimorphism, which is surjective on the sections over an affine open. -/
public theorem affine_sections_cokernel_exact {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) (U : X.affineOpens) :
    Function.Exact (f.app U.1) ((cokernel.π (C := X.Modules) f).app U.1) := by
  let T : X.Modules ⥤ ModuleCat Γ(X, U.1) := SheafOfModules.evaluation X.ringCatSheaf (op U.1)
  let _ : T.PreservesZeroMorphisms := ⟨by intros; rfl⟩
  let _ : PreservesFiniteLimits T :=
    SheafOfModules.Finite.evaluationPreservesFiniteLimits X.ringCatSheaf (op U.1)
  have him : (Abelian.image (C := X.Modules) f).IsQuasicoherent := by
    dsimp [Abelian.image]
    infer_instance
  have hs := surjective_app_of_epi_of_isAffineOpen
    (Abelian.factorThruImage (C := X.Modules) f) U
  have hex := (ShortComplex.exact_kernel (C := X.Modules)
    (cokernel.π (C := X.Modules) f)).map_of_mono_of_preservesKernel T inferInstance inferInstance
  have hh := (ShortComplex.moduleCat_exact_iff _).mp hex
  intro y
  constructor
  · intro hy
    obtain ⟨z, hz⟩ := hh y hy
    obtain ⟨x, hx⟩ := hs z
    refine ⟨x, ?_⟩
    have he := congrArg (fun g : M ⟶ N => g.app U.1 x) (Abelian.image.fac (C := X.Modules) f)
    exact he.symm.trans
      ((congrArg (fun z => (kernel.ι (C := X.Modules)
        (cokernel.π (C := X.Modules) f)).app U.1 z) hx).trans hz)
  · rintro ⟨x, rfl⟩
    exact cokernel_π_app_comp_app f U.1 x

/-! ### Bridging the three spellings of the global sections of a module

The sections of an `𝒪_X`-module `M` over an open `U` occur in three shapes: as the abelian group
`Γ(M, U)`, as the `Γ(X, U)`-module `(SheafOfModules.evaluation X.ringCatSheaf (op U)).obj M`
produced by the evaluation functor on sheaves of modules, and as
`((SheafOfModules.forget X.ringCatSheaf).obj M).obj (op U)`, read through the forgetful functor to
presheaves of modules. The three have the same underlying type and the same scalar action, but
`AlgebraicGeometry.Scheme.Modules.presheaf` and `AlgebraicGeometry.SheafOfModules.evaluation` stand
between them, so neither instance search nor the `isDefEq` of `exact` and `rw` crosses from one to
another. The bridging instances restate the existing module structure at each spelling, and the
equivalences below name the resulting identifications so that a goal may be moved between the
spellings by a rewrite instead of by relaxing transparency. -/

/-- The `Γ(X, U)`-module structure on the value at `U` of the evaluation functor applied to the
`𝒪_X`-module `M`. -/
local instance moduleEvaluationSections {X : Scheme.{u}} (M : X.Modules)
    (U : (TopologicalSpace.Opens X)ᵒᵖ) :
    Module (X.presheaf.obj U) ((SheafOfModules.evaluation X.ringCatSheaf U).obj M) :=
  inferInstanceAs (Module (X.ringCatSheaf.obj.obj U) (M.val.obj U))

/-- The `Γ(X, U)`-module structure on the value at `U` of the evaluation functor applied to a
sheaf of `X.ringCatSheaf`-modules `M`. -/
local instance moduleEvaluationSectionsSheaf {X : Scheme.{u}}
    (M : SheafOfModules.{u} X.ringCatSheaf) (U : (TopologicalSpace.Opens X)ᵒᵖ) :
    Module (X.presheaf.obj U) ((SheafOfModules.evaluation X.ringCatSheaf U).obj M) :=
  inferInstanceAs (Module (X.ringCatSheaf.obj.obj U) (M.val.obj U))

/-- The `Γ(X, U)`-module structure on the sections over `U` of the presheaf of modules underlying
an `𝒪_X`-module `M`. -/
local instance moduleForgetSections {X : Scheme.{u}} (M : X.Modules)
    (U : (TopologicalSpace.Opens X)ᵒᵖ) :
    Module (X.presheaf.obj U) (((SheafOfModules.forget X.ringCatSheaf).obj M).obj U) :=
  inferInstanceAs (Module (X.ringCatSheaf.obj.obj U) (M.val.obj U))

/-- The `Γ(X, U)`-module structure on the sections over `U` of the presheaf of modules underlying
a sheaf of `X.ringCatSheaf`-modules `M`. -/
local instance moduleForgetSectionsSheaf {X : Scheme.{u}}
    (M : SheafOfModules.{u} X.ringCatSheaf) (U : (TopologicalSpace.Opens X)ᵒᵖ) :
    Module (X.presheaf.obj U) (((SheafOfModules.forget X.ringCatSheaf).obj M).obj U) :=
  inferInstanceAs (Module (X.ringCatSheaf.obj.obj U) (M.val.obj U))

end DCAG.Algebraization

end
