/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjectiveSpaceOfModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraGrading

/-!
# The projective space of a module

For a module `V` over a commutative ring `k`, its projective space is the scheme `Proj (Sym_k V)`
over `Spec k`, where the elements of `V` have degree one.

## Main definitions

* `AlgebraicGeometry.projectiveSpaceOfModule`: The projective space associated to `V`, namely `Proj
  (Sym_k V)`.
* `AlgebraicGeometry.projectiveSpaceOfModuleToSpec`: The canonical `k`-scheme structure on the
  projective space of a `k`-module.

## References

* [Stacks Project, Tag 0FCY](https://stacks.math.columbia.edu/tag/0FCY)
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

open scoped DirectSum

universe u v

section Construction

variable (k : Type u) (V : Type v) [CommRing k] [AddCommGroup V] [Module k V]

/-- The projective space associated to `V`, namely `Proj (Sym_k V)`. -/
@[stacks 0FCY]
noncomputable abbrev projectiveSpaceOfModule : Scheme :=
  Proj (fun n ↦ SymPow.symmetricPower n k V)

end Construction

section BaseScheme

variable (k V : Type u) [CommRing k] [AddCommGroup V] [Module k V]

/-- The canonical `k`-scheme structure on the projective space of a `k`-module. -/
noncomputable def projectiveSpaceOfModuleToSpec :
    projectiveSpaceOfModule k V ⟶ Spec (.of k) :=
  Proj.toSpecZero (fun n ↦ SymPow.symmetricPower n k V) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (SymPow.symmetricPower 0 k V)))

/-- The projective space of a `k`-module is a scheme over `Spec k`. -/
noncomputable instance : (projectiveSpaceOfModule k V).Over (Spec (.of k)) where
  hom := projectiveSpaceOfModuleToSpec k V

end BaseScheme

end AlgebraicGeometry
