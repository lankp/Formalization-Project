/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/RegularSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf

/-!
# Regular sections of a sheaf of modules

A global section `s` of a sheaf of modules `L` over a sheaf of rings `O` is *regular* when
multiplication by `s`, viewed as a morphism `O ⟶ L`, is a monomorphism. For the structure
sheaf of a locally ringed space this is a pointwise condition: a section is regular exactly
when its germ at every point is a nonzerodivisor. On a scheme it can equivalently be tested
on all affine opens, or on the members of a single affine open covering.

## Main definitions

* `AlgebraicGeometry.IsRegularSection`: the morphism from the structure sheaf associated to a
  global section of a sheaf of modules is a monomorphism.

## Implementation notes

The equivalence `SheafOfModules.unitHomEquiv` identifies a global section `s` with the
module-sheaf morphism `f ↦ f • s` from the structure sheaf, so categorical monicity expresses
exactly injectivity in the source. The predicate is defined for every module sheaf; the
source's assumption that the sheaf is invertible is imposed by applications of the definition.

The structure sheaf is regarded as a sheaf of modules via `SheafOfModules.unit`. A global
section in that sense is a compatible family of sections, whose component on an open `U` is
`f.val (.op U)`; so the stalkwise criterion applies the germ map to the component on the whole
space, while the affine criteria use the components on affine opens.

## References

* [Stacks Project, Tag 01WY](https://stacks.math.columbia.edu/tag/01WY)
* [Stacks Project, Tag 01WZ](https://stacks.math.columbia.edu/tag/01WZ)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe v u w

/-! ### Nonzerodivisors and ring maps -/

namespace AlgebraicGeometry

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (DCAG.ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- A global section is regular when multiplication by it gives a monomorphism
from the structure sheaf to its module sheaf. -/
@[stacks 01WY,
  stacks 0843]
noncomputable abbrev IsRegularSection
    {L : SheafOfModules.{w}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)}
    (s : L.sections) : Prop :=
  Mono (L.unitHomEquiv.symm s)

/-- A regular element of the ring of sections on an affine open has regular germs. -/
theorem isSMulRegular_germ_of_isAffineOpen
    (X : Scheme.{u}) {U : X.Opens} (hU : IsAffineOpen U)
    {s : Γ(X, U)} (hs : IsSMulRegular Γ(X, U) s) (x : U) :
    IsSMulRegular (X.presheaf.stalk x) (X.presheaf.germ U x x.property s) := by
  have := hU.isLocalization_stalk x
  exact hs.of_isLocalization (X.presheaf.stalk x) (hU.primeIdealOf x).asIdeal.primeCompl

end AlgebraicGeometry
