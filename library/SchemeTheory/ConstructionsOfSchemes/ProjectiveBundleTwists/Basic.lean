/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundleTwists/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.GluedTwistAlgebra.Assemble
public import SchemeTheory.ConstructionsOfSchemes.SymGenDegreeOne.InvertibleTwists
public import SchemeTheory.ConstructionsOfSchemes.SymGenDegreeOne.ProjectiveBundleTwists
public import Preliminaries.SheavesOfModules.SymmetricSituation.Quasicoherence
public import SchemeTheory.MorphismsOfSchemes.Projective.BaseChange
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
public import SchemeTheory.Divisors.ProjectiveBundle.Sections
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute

/-!
# The twists `𝒪(n)` of the projective bundle of a quasi-coherent module

Let `X` be a scheme and `E` a quasi-coherent `𝒪_X`-module.
`AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X E` is the symmetric algebra `Sym(E)`, as a
sheaf of graded `𝒪_X`-algebras, and `DCAG.SymGraded.schemeProjectiveBundle` is its relative
homogeneous spectrum, the projective bundle `𝐏(E) = Proj_X(Sym(E))` with its projection `π`.

This file constructs the **twists** `𝒪_{𝐏(E)}(n)` of that bundle, proves they are invertible, and
produces the **universal degree-one map** `π^*E ⟶ 𝒪_{𝐏(E)}(1)`. All of this is unconditional
beyond quasi-coherence of `E`; in particular nothing is assumed about the rank of `E`.

The twists are the glued twists of the twist datum
`DCAG.AlgebraicGeometry.GluedTwistAlgebra.twistDataOfGradedAlgebra` of `Sym(E)` (Tag 01NR).
Since `Sym(E)` is generated in degree one over every affine open of the base
(`DCAG.SymGraded.isGeneratedInDegreeOne_schemeSheafGradedAlgebra`), they are invertible by
`DCAG.AlgebraicGeometry.TwistMapsInvertible.twistData_isInvertible` (Tag 01O4). The degree-one
map is the homogeneous-section map `ψ 1` of the twist datum, read through the identification of
`Sym¹(E)` with `E`.

## Main definitions

* `DCAG.SymGraded.projectiveBundleTwist`: the twist `𝒪_{𝐏(E)}(n)`, the degree-`n` piece of the
  glued algebra of `DCAG.SymGraded.projectiveBundleTwistData`.
* `DCAG.SymGraded.bundleComparison`, `DCAG.SymGraded.bundleTwist` and
  `DCAG.SymGraded.bundleTwistUniv`: the same twist and the same universal map carried across
  `AlgebraicGeometry.projectiveBundlePresentationsAgree` onto
  `DCAG.RelativeProj.projectiveBundle`.

## Implementation notes

`DCAG.SymGraded.schemeSheafGradedAlgebra` takes `DCAG.SymGraded.IsQuasicoherentPieces E` as
data, and a different witness gives a syntactically different graded algebra, so the declarations
here quantify over the witness `hqc`. `DCAG.SymGraded.isQuasicoherentPieces_of_isQuasicoherent`
is the canonical one, and the `…OfQuasicoherent` declarations are the specialisations at it.

`AlgebraicGeometry.projectiveBundlePresentationsAgree` states existentially that the two glueings
of `Proj_X(Sym E)` are isomorphic over `X`, so `DCAG.SymGraded.bundleComparison` is a chosen
witness. Nothing depends on which witness is chosen, only on
`DCAG.SymGraded.bundleComparison_hom_comp_toBase`.

The twist is `D.algebra.piece n` with no transport: the glued graded algebra of a twist datum
lives over the sheaf of rings of the ringed site of the relative `Proj`, and
`DCAG.CategoryTheory.RingedSite.ringSheaf_ofScheme` makes that `Scheme.ringCatSheaf` on the
nose, so a homogeneous piece is already an object of the scheme's category of modules.

`TwistData.ψ` is indexed by `n : ℕ` and lands in degree `((n : ℕ) : ℤ)`, which at `n = 1` is the
integer `1` definitionally, so the composite with the degree-one generator needs no transport.

## References

* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)

## Tag 01OB

Tag 01OB defines, for a quasi-coherent `𝒪_S`-module `E` on a scheme `S` (no finiteness
assumed), the projective bundle `π : 𝐏(E) = Proj_S(Sym(E)) ⟶ S` and the twists
`𝒪_{𝐏(E)}(n)`, which are the invertible modules of Tag 01O4. Tag 01O4's `𝒪_X(n)` are the
twists Tag 01NR constructs on the relative `Proj`, i.e. the homogeneous pieces of the glued
algebra of the canonical twist datum `twistDataOfGradedAlgebra`, and Tag 01O4 proves them
invertible because `Sym(E)` is generated in degree one. All of the definition is carried, at one
presentation of the bundle, by the four declarations of the section `Definition01OB` below:
`DCAG.SymGraded.projectiveBundleOfQuasicoherent`,
`DCAG.SymGraded.projectiveBundleProjection`, `DCAG.SymGraded.twistOfQuasicoherent` and
`DCAG.SymGraded.isInvertible_twistOfQuasicoherent`. The same bundle in the
`DCAG.RelativeProj.Situation` presentation is `DCAG.RelativeProj.projectiveBundle`, and the
twists carried over to it are `DCAG.SymGraded.bundleTwist`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open PresheafOfModules
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwists
open DCAG.AlgebraicGeometry.GluedTwistAlgebra
open DCAG.AlgebraicGeometry.TwistMapsInvertible

namespace DCAG.SymGraded

universe v u w

/-! ### The twists of the projective bundle -/

section Twists

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent]
  (hqc : IsQuasicoherentPieces E)

/-- **The twist `𝒪_{𝐏(E)}(n)` of the projective bundle of a quasi-coherent module**, the
degree-`n` piece of the glued graded algebra of twists on `𝐏(E) = Proj_X(Sym(E))`. -/
@[ega "II 4.1.1"]
def projectiveBundleTwist (n : ℤ) : (schemeProjectiveBundle E hqc).scheme.Modules :=
  (projectiveBundleTwistData E hqc).algebra.piece n

end Twists

/-! ### The twists on the other presentation of the bundle -/

section Transport

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent]
  (hqc : IsQuasicoherentPieces E)

/-- **The chosen isomorphism over the base between the two presentations of `𝐏(E)`**: the
`SheafGradedAlgebra` glueing `DCAG.SymGraded.schemeProjectiveBundle` and the `Situation`
glueing `DCAG.RelativeProj.projectiveBundle`, chosen from
`AlgebraicGeometry.projectiveBundlePresentationsAgree`. -/
def bundleComparison :
    (schemeProjectiveBundle E hqc).scheme ≅ DCAG.RelativeProj.projectiveBundle X E :=
  (AlgebraicGeometry.projectiveBundlePresentationsAgree E hqc).choose

/-- The comparison is a morphism over the base. -/
theorem bundleComparison_hom_comp_toBase :
    (bundleComparison E hqc).hom ≫ DCAG.RelativeProj.projectiveBundleToBase X E =
      (schemeProjectiveBundle E hqc).toBase :=
  (AlgebraicGeometry.projectiveBundlePresentationsAgree E hqc).choose_spec

/-- **The twist `𝒪_{𝐏(E)}(n)` on `DCAG.RelativeProj.projectiveBundle`**: the twist
`DCAG.SymGraded.projectiveBundleTwist`, pulled back along the comparison
`DCAG.SymGraded.bundleComparison`. -/
def bundleTwist (n : ℤ) : (DCAG.RelativeProj.projectiveBundle X E).Modules :=
  (Scheme.Modules.pullback (bundleComparison E hqc).inv).obj (projectiveBundleTwist E hqc n)

end Transport

end DCAG.SymGraded

end
