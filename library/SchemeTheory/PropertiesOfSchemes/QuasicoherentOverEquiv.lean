/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/QuasicoherentOverEquiv.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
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
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import SchemeTheory.Descent.FpqcQuasicoherent
public import SchemeTheory.Descent.QuasiCoherent.Effective
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import SchemeTheory.Schemes.QcohLimits.Basic

/-!
# Quasi-coherent modules on the slice site of an open

For an open `U` of a scheme `X`, `AlgebraicGeometry.Scheme.Modules.overEquiv` identifies the modules
over `X.ringCatSheaf.over U` with those on the scheme `U`.

## Main results

* `DCAG.Modules.isQuasicoherent_restrict_of_slice`: `M|_U` is quasi-coherent if `M.over U` is.
* `DCAG.Modules.isQuasicoherent_overEquiv_kernel`: kernels of quasi-coherent modules
* `DCAG.Modules.isQuasicoherent_overEquiv_sigma`: finite sums of copies of `M.over U`

## References

* [Stacks Project, Tag 01LB](https://stacks.math.columbia.edu/tag/01LB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace DCAG.Modules

variable {X : Scheme.{u}}

/-- The module on `U` that corresponds to `M.over U` is `M|_U`. -/
def overEquivObjOverIso (U : X.Opens) (M : X.Modules) :
    (Scheme.Modules.overEquiv U).functor.obj (M.over U) ≅ M.restrict U.ι :=
  (Scheme.Modules.overFunctorEquiv U).app M

/-- If `M.over U` is isomorphic to a module `K` whose corresponding module on `U` is quasi-coherent,
then `M|_U` is quasi-coherent. -/
theorem isQuasicoherent_restrict_of_slice (U : X.Opens) (M : X.Modules)
    {K : SheafOfModules.{u} (X.ringCatSheaf.over U)} (e : M.over U ≅ K)
    (h : ((Scheme.Modules.overEquiv U).functor.obj K).IsQuasicoherent) :
    (M.restrict U.ι).IsQuasicoherent :=
  DCAG.Descent.isQuasicoherent_of_iso
    (((Scheme.Modules.overEquiv U).functor.mapIso e).symm ≪≫ overEquivObjOverIso U M) h

/-- If the modules on `U` that correspond to `A` and `B` are quasi-coherent, then so is that of the
kernel of a morphism `A ⟶ B`. -/
theorem isQuasicoherent_overEquiv_kernel (U : X.Opens)
    {A B : SheafOfModules.{u} (X.ringCatSheaf.over U)} (f : A ⟶ B)
    (hA : ((Scheme.Modules.overEquiv U).functor.obj A).IsQuasicoherent)
    (hB : ((Scheme.Modules.overEquiv U).functor.obj B).IsQuasicoherent) :
    ((Scheme.Modules.overEquiv U).functor.obj (kernel f)).IsQuasicoherent := by
  have := hA
  have := hB
  exact DCAG.Descent.isQuasicoherent_of_iso
    (PreservesKernel.iso (Scheme.Modules.overEquiv U).functor f).symm
    (DCAG.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel
      ((Scheme.Modules.overEquiv U).functor.map f))

/-- A finite sum of quasi-coherent modules on a scheme is quasi-coherent; the instance for sums has
an index type in the universe of the scheme. -/
theorem isQuasicoherent_sigma_fin {Y : Scheme.{u}} {m : ℕ} (N : Fin m → Y.Modules)
    (h : ∀ i, (N i).IsQuasicoherent) : (∐ N).IsQuasicoherent :=
  DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_colimit
    (Discrete.functor N) fun i ↦ h i.as

/-- For a quasi-coherent module `M`, the module on `U` that corresponds to a finite sum of copies of
`M.over U` is quasi-coherent. -/
theorem isQuasicoherent_overEquiv_sigma (U : X.Opens) (M : X.Modules)
    [M.IsQuasicoherent] (m : ℕ) :
    ((Scheme.Modules.overEquiv U).functor.obj (∐ fun _ : Fin m ↦ M.over U)).IsQuasicoherent :=
  DCAG.Descent.isQuasicoherent_of_iso
    (PreservesCoproduct.iso (Scheme.Modules.overEquiv U).functor
      (fun _ : Fin m ↦ M.over U)).symm <| isQuasicoherent_sigma_fin _ fun _ ↦
    DCAG.Descent.isQuasicoherent_of_iso (overEquivObjOverIso U M).symm inferInstance

end DCAG.Modules
