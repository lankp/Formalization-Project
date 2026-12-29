/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/HomComplexExtGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Preliminaries.DifferentialGradedAlgebra.Octahedron
public import Preliminaries.DifferentialGradedAlgebra.QuasiIsomorphisms
public import Preliminaries.DifferentialGradedAlgebra.Module.DGCategoryClosedMaps
public import Preliminaries.DifferentialGradedAlgebra.Module.HomCohomology
public import Preliminaries.DifferentialGradedAlgebra.Module.LeftOrthogonalAcyclicGeneral
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DifferentialGradedAlgebra.DGCategory

/-! # The cohomology of the differential graded Hom complex is `Ext` in the derived category

Let `(A, d)` be a differential graded algebra over a commutative ring `R`, with the base ring, the
algebra and the modules in three independent universes, and let `L` and `M` be right differential
graded `A`-modules. The differential graded category of Tag 09LC attaches to them the Hom complex

`Hom^•_{(A, d)}(L, M) : ⋯ ⟶ Hom^n(L, M) ⟶ Hom^{n + 1}(L, M) ⟶ ⋯`

of abelian groups, whose degree-`n` term is the group of degree-`n` homogeneous right `A`-linear
maps `L → M`. This file computes its cohomology:

* `H^n(Hom^•_{(A, d)}(L, M)) = Hom_{K(A, d)}(L, M[n])` — Tag 09LC in every degree;
* `H^n(Hom^•_{(A, d)}(L, M)) = Ext^n_{D(A, d)}(L, M)` whenever `L` is orthogonal on the left to the
  acyclic modules, in particular whenever `L` has property (P).

The second statement is the content that Tag 0CS5 and Tag 0BYW together provide — degree-`n`
cohomology of `RHom(L, M)` is `Ext^n_{D(A, d)}(L, M)`, and ordinary differential graded Hom
computes `RHom` out of a module with property (P) — in the one form in which Tag 0CS6 needs it,
and at universes at which those two tags are not available; see the implementation notes.

## Main definitions

* `DifferentialGradedModule.General.homOfClosed`: the homomorphism `L ⟶ M[n]` attached to a closed
  degree-`n` homogeneous map, which is Tag 09LC's identification on cocycles.
* `DifferentialGradedModule.General.homComplexExtEquiv`: the identification
  `H^n(Hom^•_{(A, d)}(L, M)) ≅ Ext^n_{D(A, d)}(L, M)` at a module orthogonal on the left to the
  acyclic ones.

## Implementation notes

*Why this is not an instance of Tags 0BYW and 0CS5.* Those two tags are formalized in
`Preliminaries.DifferentialGradedAlgebra.Module.DerivedHomLeftOrthogonal` and
`StacksFrontier.Algebra.DifferentialGraded.Module.DerivedHomExtIso`, as statements about a
`DifferentialGradedModule.DerivedHomData` — a right derived functor of internal hom out of a
bimodule. Both are available only on the diagonal: `R : Type u` together with
`DifferentialGradedAlgebra.{u, u} R` and modules in `Type u`, because they are built over
`DifferentialGradedModule.quasiIsomorphisms'` and
`DifferentialGradedModule.degreeZeroCohomologyOnHomotopy'`, which exist at a single universe only.
An endomorphism differential graded algebra of a complex of sheaves is an algebra over `ℤ` whose
carrier lies in the section universe of the site, so the diagonal is satisfiable there only for
the zero universe.

What is formalized here is not the general statement of those tags but the composite they
produce for `Ext` out of a *module* — the route through the derived functor is replaced by the
direct one, which needs no derived functor and no bimodule at all: Tag 09LC identifies the
cohomology of the Hom complex with the morphism groups of `K(A, d)`, and Tag 09KY's mechanism
turns those into the morphism groups of `D(A, d)` at a left-orthogonal module. Every ingredient of
that route is already universe polymorphic, so no part of the single-universe family has to be
lifted.

*Why the quasi-isomorphisms are the unprimed ones.* `DifferentialGradedModule.quasiIsomorphisms`
of `Preliminaries.DifferentialGradedAlgebra.QuasiIsomorphisms` is polymorphic in all three universes
and is the
class over which `StacksFrontier.Algebra.DGA.DerivedCategory` builds `D(A, d)`; the primed class of
`Preliminaries.DifferentialGradedAlgebra.Module.QuasiIsomorphism` is the same formula at equal
universes but is attached to a different pretriangulated structure on `K(A, d)`, and the two
families cannot yet be merged — see the `Naming` section of
`Preliminaries.DifferentialGradedAlgebra.QuasiIsomorphisms`. Nothing below touches the primed class.

*Why Tag 09LC is reached in every degree at once.* A closed degree-`n` homogeneous map `L → M` is
the same thing as a homomorphism `L ⟶ M[n]` of differential graded modules, with the same
underlying `R`-linear map, and it is a coboundary exactly when that homomorphism is null-homotopic:
these are `DifferentialGradedModule.homogeneousMapDifferential_eq_zero_iff_exists_hom_shift` and
`DifferentialGradedModule.homotopic_zero_iff_exists_homogeneousMapDifferential`, the two statements
of Tag 09LC that are already stated for an arbitrary degree. So the degree-`n` cohomology of the
Hom complex is read off directly, with no reduction to degree zero and no sign bookkeeping across a
shift of the complex.

*How the cohomology group is presented.* Mathlib's `CategoryTheory.ShortComplex.abHomologyIso`
presents the homology of a short complex of abelian groups as `ker g / range f`, by an explicit
left homology datum; the degree-`n` cohomology of a cochain complex is the homology of the short
complex of degrees `n - 1, n, n + 1`. The identification below is therefore a quotient-group
isomorphism, obtained from `QuotientAddGroup.quotientKerEquivOfSurjective`, and
`DifferentialGradedModule.General.homComplexHomologyEquiv_mk` records what it does on a
cocycle.

## References

* [Stacks Project, Tag 09LC](https://stacks.math.columbia.edu/tag/09LC)
* [Stacks Project, Tag 09KW](https://stacks.math.columbia.edu/tag/09KW)
* [Stacks Project, Tag 09KY](https://stacks.math.columbia.edu/tag/09KY)
* [Stacks Project, Tag 09KM](https://stacks.math.columbia.edu/tag/09KM)
* [Stacks Project, Tag 0BYW](https://stacks.math.columbia.edu/tag/0BYW)
* [Stacks Project, Tag 0CS5](https://stacks.math.columbia.edu/tag/0CS5)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v w

namespace DifferentialGradedModule.General

variable {R : Type u} [CommRing R] (A : DifferentialGradedAlgebra.{u, v} R)

/-! ### The Hom complex -/

variable (L M : DifferentialGradedModule.{u, v, w} A)

/-! ### Closed homogeneous maps and homomorphisms into the shift -/

/-- **The homomorphism `L ⟶ M[n]` attached to a closed degree-`n` homogeneous map** (Tag 09LC):
the same underlying `R`-linear map, read as a homomorphism of differential graded modules into the
`n`-th shift of the target. -/
def homOfClosed {n : ℤ} (f : ↥(HomogeneousMap A L M n))
    (hf : homogeneousMapDifferential A f = 0) : Hom L (shift M n) :=
  ((homogeneousMapDifferential_eq_zero_iff_exists_hom_shift A L M n f).mp hf).choose

/-- The homomorphism attached to a closed degree-`n` homogeneous map has that map as its
underlying `R`-linear map. -/
@[simp] theorem homOfClosed_toFun {n : ℤ} (f : ↥(HomogeneousMap A L M n))
    (hf : homogeneousMapDifferential A f = 0) :
    (homOfClosed A L M f hf).toFun = (f : L.M →ₗ[R] M.M) :=
  ((homogeneousMapDifferential_eq_zero_iff_exists_hom_shift A L M n f).mp hf).choose_spec

/-- A homomorphism into the `n`-th shift of the target is determined by its underlying `R`-linear
map, so it is the one attached to the closed degree-`n` homogeneous map it is. -/
theorem eq_homOfClosed {n : ℤ} (f : ↥(HomogeneousMap A L M n))
    (hf : homogeneousMapDifferential A f = 0) (g : Hom L (shift M n))
    (hg : g.toFun = (f : L.M →ₗ[R] M.M)) : g = homOfClosed A L M f hf :=
  Hom.ext (by rw [hg, homOfClosed_toFun])

/-- The underlying `R`-linear map of a homomorphism `L ⟶ M[n]` is a degree-`n` homogeneous right
`A`-linear map `L → M`. -/
theorem toFun_mem_homogeneousMapSubmodule {n : ℤ} (g : Hom L (shift M n)) :
    g.toFun ∈ homogeneousMapSubmodule A L M n :=
  ⟨fun i x hx => g.map_grading i x hx, fun a x => g.map_smul x a⟩

end DifferentialGradedModule.General

end
