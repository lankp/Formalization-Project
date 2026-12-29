/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/CoherentAdicSystem/AffineComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.Sections
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import Preliminaries.SheavesOfModules.FiniteType
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Basic
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Flat.LimitExactness
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.TensorLimit
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotPow
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Finiteness
import SchemeTheory.Schemes.InternalHomTilde.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Modules on an affine scheme and their global sections

Let `X` be an affine scheme. Global sections over `⊤` identify the quasi-coherent modules on `X`
with the modules over `Γ(X, ⊤)`; this file proves the parts of that identification used for
coherent adic systems on affine schemes (Stacks 087W).

The quasi-inverse is `affineTilde`: the module `M` goes to `M̃` on `Spec Γ(X, ⊤)`, restricted back
along `X.isoSpec.hom`. It is left adjoint to global sections (`affineTildeAdjunction`) and fully
faithful, so the unit `M ⟶ Γ(M̃, ⊤)` is an isomorphism; and on a Noetherian affine scheme it sends
finite modules to coherent sheaves and realizes a surjection of finite modules as a sheaf quotient
by an ideal power.

In the other direction, a coherent module on a Noetherian affine scheme has finite global
sections, and a module annihilated by `I ^ n` on global sections has `I ^ n M = 0` as sheaves.

## Implementation notes

The affine scheme is used as given rather than replaced by a spectrum, so two restrictions appear:
`X.isoSpec.hom : X ⟶ Spec Γ(X, ⊤)` and its inverse `(isAffineOpen_top X).fromSpec`. They are the
same morphism up to `IsAffineOpen.fromSpec_top`, which is what makes
`affineRestrictionEquivalence` an equivalence.

## References

* [Stacks Project, Tag 087W](https://stacks.math.columbia.edu/tag/087W)
* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Coherent

/-! ### Bridging instances for the scalar action on sections

The module structure on sections is declared over `X.ringCatSheaf.obj.obj U` in
`Mathlib.Algebra.Category.ModuleCat.Sheaf` and over `Γ(X, U)` in
`Mathlib.AlgebraicGeometry.Modules.Sheaf`, and instance search cannot cross the `TopCat.Sheaf`
definition to see that the two agree. The bridging instances are stated once in
`Completion.IdealPowerQuasicoherent` and re-enabled here. -/

attribute [local instance] DCAG.Algebraization.sectionsModuleΓ
  DCAG.Algebraization.sectionsModuleΓSheaf DCAG.Algebraization.sectionsModuleRingCatSheaf

local instance moduleEvaluationΓ {X : Scheme.{u}} (M : X.Modules) (U : (Opens X)ᵒᵖ) :
    Module (X.presheaf.obj U) ((SheafOfModules.evaluation X.ringCatSheaf U).obj M) :=
  inferInstanceAs (Module (X.ringCatSheaf.obj.obj U) (M.val.obj U))

local instance moduleRestrictScalarsSections {X : Scheme.{u}} (M : X.Modules)
    {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) :
    Module (X.presheaf.obj V)
      ((ModuleCat.restrictScalars (X.ringCatSheaf.obj.map i).hom).obj (M.val.obj V)) :=
  inferInstanceAs (Module (X.ringCatSheaf.obj.obj V)
    ((ModuleCat.restrictScalars (X.ringCatSheaf.obj.map i).hom).obj (M.val.obj V)))

attribute [local instance] DCAG.Algebraization.sectionsSMulCommClassΓ

/-- Being of finite type is invariant under isomorphism, at the universe instantiation that
`X.Modules` for `X : Scheme.{u}` requires. -/
public theorem isFiniteType_of_iso_local {X : Scheme.{u}} {M N : X.Modules}
    (e : M ≅ N) (hM : M.IsFiniteType) : N.IsFiniteType := by
  obtain ⟨σ, hσ⟩ : ∃ σ : M.LocalGeneratorsData.{u, u, u, u}, σ.IsFiniteType :=
    hM.exists_localGeneratorsData
  let τ : N.LocalGeneratorsData.{u, u, u, u} := {
    I := σ.I
    X := σ.X
    coversTop := σ.coversTop
    generators := fun i => (σ.generators i).equivOfIso
      ((SheafOfModules.overFunctor X.ringCatSheaf (σ.X i)).mapIso e) }
  exact SheafOfModules.IsFiniteType.mk (M := N) ⟨τ, ⟨fun i => ⟨(hσ.isFiniteType i).finite⟩⟩⟩

/-- An affine scheme is locally Noetherian as soon as its ring of global sections is. -/
public theorem isLocallyNoetherian_of_isNoetherianRing_top (X : Scheme.{u}) [IsAffine X]
    [IsNoetherianRing Γ(X, ⊤)] : IsLocallyNoetherian X :=
  isLocallyNoetherian_of_affine_cover
    (S := fun _ : Unit => ⟨⊤, isAffineOpen_top X⟩) (by simp) (fun _ => inferInstance)

/-- Pullback along an isomorphism of schemes is an equivalence on modules. -/
public alias pullback_isEquivalence_of_iso :=
  AlgebraicGeometry.isEquivalence_modulesPullback_of_iso

/-- A map out of `M` whose target is annihilated by `I ^ n` on every affine open kills the
subsheaf `I ^ n M`: the subsheaf is contained in the sectionwise kernel. -/
public theorem idealPowerMultiple_le_kernelSubmodule {X : Scheme.{u}}
    (I : X.IdealSheafData) (n : ℕ) {M N : X.Modules} (f : M ⟶ N)
    (h : ∀ U : X.affineOpens, I.ideal U ^ n •
      (⊤ : Submodule Γ(X, U) Γ(N, U)) = ⊥) :
    DCAG.Algebraization.idealPowerMultiple I n M ≤ DCAG.Algebraization.kernelSubmodule f := by
  apply (DCAG.Algebraization.idealPowerMultiple_le_iff _ _ _ _).mpr
  intro U
  apply Submodule.smul_le.mpr
  intro a ha x _
  rw [DCAG.Algebraization.kernelSubmodule_toSubmodule_obj]
  change f.app U.1 (a • x) = 0
  rw [Scheme.Modules.Hom.app_smul]
  simpa only [h U, Submodule.mem_bot] using
    Submodule.smul_mem_smul ha (Submodule.mem_top (x := f.app U.1 x))

end DCAG.Coherent

end
