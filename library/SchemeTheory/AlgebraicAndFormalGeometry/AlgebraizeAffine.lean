/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/AlgebraizeAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingComplex
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingConstruction
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence
public import SchemeTheory.AlgebraicAndFormalGeometry.FormalPullback
public import SchemeTheory.CohomologyOfSchemes.DerivedPushforward.Basic
public import SchemeTheory.CohomologyOfSchemes.FormalGeometry.CoherentAdicSystem.Equivalence
public import SchemeTheory.Descent.QuasiCoherent.Zariski
import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.Sections
import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
import SchemeTheory.Schemes.QcohLimits.Basic

/-!
# Sections of a cokernel on affine opens

## Main results

* `DCAG.Algebraization.affine_sections_cokernel_exact`: sections over an affine open are right exact
  on quasi-coherent modules.

## References

* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Algebraization

/-- The projection to the cokernel of `f` is zero on the image of `f`. -/
private theorem cokernel_π_app_comp_app {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    (U : X.Opens) (x : Γ(M, U)) : (cokernel.π (C := X.Modules) f).app U (f.app U x) = 0 :=
  congrArg (fun g : M ⟶ cokernel (C := X.Modules) f ↦ g.app U x)
    (cokernel.condition (C := X.Modules) f)

/-- For quasi-coherent modules `M` and `N` and an affine open `U`, the sequence
`M(U) ⟶ N(U) ⟶ (coker f)(U)` is exact. -/
theorem affine_sections_cokernel_exact {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) (U : X.affineOpens) :
    Function.Exact (f.app U.1) ((cokernel.π (C := X.Modules) f).app U.1) := by
  let T : X.Modules ⥤ ModuleCat Γ(X, U.1) :=
    _root_.SheafOfModules.evaluation X.ringCatSheaf (op U.1)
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
    have he := congrArg (fun g : M ⟶ N ↦ g.app U.1 x) (Abelian.image.fac (C := X.Modules) f)
    exact he.symm.trans
      ((congrArg (fun z ↦ (kernel.ι (C := X.Modules)
        (cokernel.π (C := X.Modules) f)).app U.1 z) hx).trans hz)
  · rintro ⟨x, rfl⟩
    exact cokernel_π_app_comp_app f U.1 x

end DCAG.Algebraization
