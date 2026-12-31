/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FittingIdeal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Preliminaries.MoreOnAlgebra.Fitting.Basic

/-!
# Fitting ideals of modules on an algebraic space

The `r`-th Fitting ideal sheaf of an `𝒪_F`-module on an algebraic space `F` is the smallest sheaf of
ideals of `𝒪_F` whose sections over every affine étale chart contain the Fitting ideal of the
sections of the module.

## Main definitions

* `AlgebraicGeometry.Space.chartRing` is the commutative ring `𝒪_F(U)` for an étale chart `U`.
* `AlgebraicGeometry.Space.fittingIdealOnChart` is the Fitting ideal of the sections over one chart.
* `AlgebraicGeometry.Space.fittingIdeal` is the Fitting ideal sheaf.

## Main results

* `AlgebraicGeometry.Space.fittingIdeal_le` and
  `AlgebraicGeometry.Space.mem_fittingIdeal_of_mem_fittingIdealOnChart`: the universal property of
  the Fitting ideal sheaf.

## Implementation notes

`AlgebraicGeometry.Space.fittingIdeal` is an infimum in the complete lattice of sheaf submodules.
The Fitting ideal over a chart is defined only if the sections over the chart are a finite module,
so the condition in the infimum is a `dite`.

## References

* [Stacks Project, Tag 0CZ5](https://stacks.math.columbia.edu/tag/0CZ5)
* [Stacks Project, Tag 07Z9](https://stacks.math.columbia.edu/tag/07Z9)
-/

@[expose] public section

open CategoryTheory Opposite

universe u v r m

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

namespace Submodule

/-- A section lies in an infimum of submodules of a sheaf of modules if and only if it lies in each
of them. -/
theorem mem_sInf_obj {M : SheafOfModules.{m} R} (s : Set M.Submodule) (X : Cᵒᵖ)
    (x : M.val.obj X) :
    x ∈ (sInf s).toSubmodule.obj X ↔ ∀ N ∈ s, x ∈ N.toSubmodule.obj X := by
  simp [SheafOfModules.Submodule.toSubmodule_sInf, PresheafOfModules.Submodule.sInf_obj]

end Submodule

end SheafOfModules

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-! ### The ring of sections over a chart -/

/-- The ring `𝒪_F(U)` of sections of the structure sheaf over an étale chart `U` of `F`. -/
noncomputable abbrev chartRing (U : SmallEtale B S hS F) : Type u :=
  ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).obj.obj (op U)

/-- The ring `𝒪_F(U)` is commutative. Its `Ring` structure is that of the structure sheaf, over
which the sections of an `𝒪_F`-module are modules. -/
noncomputable instance instCommRingChartRing (U : SmallEtale B S hS F) :
    CommRing (chartRing B S hS F hF U) :=
  letI r : Ring (chartRing B S hS F hF U) := inferInstance
  { r with mul_comm := fun a b ↦ mul_comm (G := (structureSheaf B S hS F hF).obj.obj (op U)) a b }

/-! ### The Fitting ideal on one chart -/

/-- The `r`-th Fitting ideal of the sections of an `𝒪_F`-module over an étale chart `U`, an ideal of
`𝒪_F(U)`. -/
noncomputable def fittingIdealOnChart
    (G : Modules.{u, m} B S hS F hF) (r : ℕ) (U : SmallEtale B S hS F)
    [Module.Finite (chartRing B S hS F hF U) (G.val.obj (op U))] :
    Ideal (chartRing B S hS F hF U) :=
  Module.fittingIdeal (M := G.val.obj (op U)) (r : ℤ)

/-! ### The Fitting ideal sheaf -/

/-- The `r`-th Fitting ideal sheaf of an `𝒪_F`-module: the smallest sheaf submodule of `𝒪_F` whose
sections over every affine étale chart contain the Fitting ideal of the sections of the module. -/
noncomputable def fittingIdeal (G : Modules.{u, m} B S hS F hF) (r : ℕ) :
    (SheafOfModules.unit
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O))).Submodule := by
  classical
  exact sInf { I | ∀ U : SmallEtale B S hS F,
    IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U) →
    ∀ a, (if h : Module.Finite (chartRing B S hS F hF U) (G.val.obj (op U)) then
        letI := h
        a ∈ fittingIdealOnChart B S hS F hF G r U
      else False) → a ∈ I.toSubmodule.obj (op U) }

variable {B S hS F hF}

/-- The Fitting ideal sheaf is contained in every sheaf submodule of `𝒪_F` whose sections over each
affine étale chart contain the Fitting ideal on that chart. -/
theorem fittingIdeal_le (G : Modules.{u, m} B S hS F hF) (r : ℕ)
    {I : (SheafOfModules.unit
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))).Submodule}
    (hI : ∀ V : SmallEtale B S hS F,
      IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj V) →
      ∀ (b : chartRing B S hS F hF V)
        (_ : Module.Finite (chartRing B S hS F hF V) (G.val.obj (op V))),
        b ∈ fittingIdealOnChart B S hS F hF G r V → b ∈ I.toSubmodule.obj (op V)) :
    fittingIdeal B S hS F hF G r ≤ I := by
  refine sInf_le fun V hV b hb ↦ ?_
  split at hb
  · exact hI V hV b ‹_› hb
  · exact hb.elim

/-- The Fitting ideal on an affine étale chart is contained in the sections of the Fitting ideal
sheaf over that chart. -/
theorem mem_fittingIdeal_of_mem_fittingIdealOnChart (G : Modules.{u, m} B S hS F hF) (r : ℕ)
    (U : SmallEtale B S hS F)
    (hU : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U))
    [Module.Finite (chartRing B S hS F hF U) (G.val.obj (op U))]
    (a : chartRing B S hS F hF U)
    (ha : a ∈ fittingIdealOnChart B S hS F hF G r U) :
    a ∈ (fittingIdeal B S hS F hF G r).toSubmodule.obj (op U) := by
  classical
  refine (SheafOfModules.Submodule.mem_sInf_obj
    (M := SheafOfModules.unit
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O))) _ (op U) a).mpr fun I hI ↦ ?_
  exact hI U hU a (by simpa using ⟨‹_›, ha⟩)

end AlgebraicGeometry.Space

end
