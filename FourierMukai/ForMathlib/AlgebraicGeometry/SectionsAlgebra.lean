/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.AlgebraicGeometry.SectionsAlgebra.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# The algebra of sections of a scheme over an affine base

For a scheme $X \to \operatorname{Spec}(k)$ over a commutative ring $k$, the rings $\Gamma(U,
\mathcal{O}_X)$ are $k$-algebras (`AlgebraicGeometry.Scheme.sectionsAlgebra`, in
`SectionsAlgebra/Defs.lean`).

## Main results

* `AlgebraicGeometry.Scheme.isScalarTower_sectionsAlgebra`: the restriction maps are maps of
  $k$-algebras.
* `AlgebraicGeometry.Scheme.flat_sectionsAlgebra`: the sections over an affine open subset are flat
  over $k$ if $X$ is.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable (k : Type u) [CommRing k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The restriction maps of $\mathcal{O}_X$ are maps of $k$-algebras. -/
theorem isScalarTower_sectionsAlgebra {U U' : X.Opens} (h : U' ≤ U) :
    letI := sectionsAlgebra k f U
    letI := sectionsAlgebra k f U'
    letI := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
    IsScalarTower k Γ(X, U) Γ(X, U') := by
  let := sectionsAlgebra k f U
  let := sectionsAlgebra k f U'
  let := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  refine .of_algebraMap_eq' ?_
  have H : (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U' le_top =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U le_top) ≫ X.presheaf.map (homOfLE h).op :=
    (whisker_eq _ (Scheme.Hom.appLE_map f _ _).symm).trans (Category.assoc _ _ _).symm
  exact congrArg CommRingCat.Hom.hom H

/-- For $f \colon X \to \operatorname{Spec}(k)$ flat and an affine open subset $U$, the $k$-algebra
$\Gamma(U, \mathcal{O}_X)$ is flat. -/
theorem flat_sectionsAlgebra [Flat f] {U : X.Opens} (hU : IsAffineOpen U) :
    letI := sectionsAlgebra k f U
    Module.Flat k Γ(X, U) := by
  let := sectionsAlgebra k f U
  rw [← RingHom.flat_algebraMap_iff, RingHom.algebraMap_toAlgebra, CommRingCat.hom_comp]
  exact .comp (.of_bijective (ConcreteCategory.bijective_of_isIso _))
    (HasRingHomProperty.appLE @Flat f inferInstance ⟨_, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top)

end AlgebraicGeometry.Scheme
