/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/CoherentAdicSystem/Equivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import SchemeTheory.PropertiesOfSchemes.SubmoduleCompleteLattice
public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicSystem.AffineComparison
public import Preliminaries.Tags.StacksAttribute

/-!
# Coherent adic systems on an affine scheme

Let `X` be an affine Noetherian scheme and `I ⊆ Γ(X, ⊤)` an ideal. This file proves Stacks 087W:
the category `Coh(X, I)` of coherent adic systems along `I` is equivalent to the category of
finite modules over the `I`-adic completion of `Γ(X, ⊤)`, and the equivalence is computed by the
inverse limit of global sections.

In one direction, a coherent adic system `(F_n)` has finite global sections at each level, the
transitions are surjective with kernel `I ^ (n+1)` times the sections, so by Stacks 09B8 the
inverse limit `lim Γ(F_n, ⊤)` is `I`-adically complete with surjective projections and kernels the
ideal-power multiples; its completion is therefore a finite module over the completed ring. That
assignment is fully faithful because global sections are fully faithful on quasi-coherent modules
and a morphism of limits is induced by a morphism of the towers.

In the other direction, a finite module `N` over the completion gives the tower
`n ↦ N / I ^ (n+1) N` of finite `Γ(X, ⊤)`-modules, and applying `affineTilde` termwise produces a
coherent adic system whose limit of global sections is `N` again.

## Implementation notes

The system is indexed by `ℕᵒᵖ` and is zero-indexed: term `n` represents the Stacks source's
`F_{n+1}`. The ideal sheaf attached to `I` is `Scheme.IdealSheafData.ofIdealTop I`, whose ideal of
sections over an affine open `U` is the image of `I` under restriction; on `U = ⊤` that image is
`I` itself, which is the only place the affineness of `X` enters the kernel computation.

An affine scheme is used rather than a chosen presentation as a spectrum, so the quasi-inverse of
global sections is `affineTilde`, built in `AffineComparison` from restriction along
`X.isoSpec.hom`.

The auxiliary results are public, since the body of `coherentAdicSystemsEquivFGModuleCat` is
exposed and mentions them. No heartbeat limit is raised: the construction of the system attached
to a finite module fits inside the default budget as written, and fullness does once the
identification of the functor's action
on a morphism is split off as `coherentSystemToFGModuleFunctor_map_hom_hom` and the remaining
rewrites are replaced by explicit `congrArg` steps, which avoids re-checking a rewrite motive
against the functor's unfolded body.

## References

* [Stacks Project, Tag 087W](https://stacks.math.columbia.edu/tag/087W)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Coherent

/-- On the whole of an affine scheme the ideal of `Scheme.IdealSheafData.ofIdealTop I` is `I`. -/
public theorem ofIdealTop_ideal_top (X : Scheme.{u}) [IsAffine X] (I : Ideal Γ(X, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop I).ideal ⟨⊤, isAffineOpen_top X⟩ = I := by
  rw [Scheme.IdealSheafData.ofIdealTop_ideal]
  have hmap : (X.presheaf.map (homOfLE (le_top (a := (⊤ : X.Opens)))).op).hom =
      RingHom.id _ := by
    rw [show (homOfLE (le_top (a := (⊤ : X.Opens)))).op = 𝟙 (op (⊤ : X.Opens)) from
      Subsingleton.elim _ _]
    ext a
    exact congrArg (fun f => f a) (X.presheaf.map_id (op (⊤ : X.Opens)))
  rw [hmap, Ideal.map_id]

end DCAG.Coherent

end
