/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LocalCohomology/CanonicalSectionsMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import SchemeTheory.CohomologyOfSchemes.InjectiveQcoh.IdealPowerQuasicoherent
public import SchemeTheory.Schemes.QcohLimits.Basic
public import SchemeTheory.Divisors.AlgebraicGeometry.RegularImmersion.Basic
public import SchemeTheory.PropertiesOfSchemes.IdealPowerMultiple
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import SchemeTheory.MorphismsOfSchemes.Closure.ImageQuasicoherent
public import Preliminaries.SheavesOfModules.FiniteType
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.UnitStalk
import SchemeTheory.Descent.FpqcQuasicoherent
import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact

/-!
# The canonical map from ideal-power duals to sections on an open complement

Let `X` be a scheme, let `I` be a quasi-coherent sheaf of ideals on `X` given by its
affine-local ideal data, and let `F` be an `𝒪_X`-module. Writing `U` for the open complement
of the support of `I`, a morphism `φ : I ^ n • 𝒪_X ⟶ F` has a canonical value in `Γ(F, U)`:
over `U` the subsheaf `I ^ n • 𝒪_X` contains the unit section, and one evaluates `φ` on it.
These values are compatible with the inclusions `I ^ (n + 1) • 𝒪_X ⊆ I ^ n • 𝒪_X`, so they
assemble into a map
`colim_n Hom(I ^ n • 𝒪_X, F) ⟶ Γ(F, U)`.

This file constructs that map and pins it down by its local evaluation property. It is the
map whose injectivity and surjectivity are the content of Stacks tags 01PQ and 01YB; neither
is proved here.

## Main definitions

* `DCAG.LocalCohomology.idealComplement`: the open complement `X \ V(I)` of the support of
  an ideal sheaf.

## Main results

* `DCAG.LocalCohomology.exists_fin_affineOpen_cover`,
  `DCAG.LocalCohomology.preservesFiniteLimits_restrictFunctor` and
  the reduction-to-a-cover ingredients the same argument needs (quasi-coherence of a pullback
  along an open immersion is
  `DCAG.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback_of_isOpenImmersion`,
  library/Preliminaries/SheavesOfModules/AffineBaseChange/Basic.lean:131, the one declaration of it
  in
  this tree).

## Implementation notes

The ideal powers are the sheaf-of-modules subobjects
`DCAG.AlgebraicGeometry.IdealPower.idealPowerMultiple`, and the transition maps of
`idealPowerSystem` are its inclusions
`DCAG.AlgebraicGeometry.IdealPower.idealPowerMultipleMap`. The target of the canonical map is
the module of sections over the complement of the support of Mathlib's
`AlgebraicGeometry.Scheme.IdealSheafData`.

`canonicalMapToSections` is bundled as a subtype: the map together with the statement that on
any open `V` disjoint from `V(I)` and any section `s` of `I ^ n • 𝒪_X` over `V` whose image in
`𝒪_X` is `1`, the restriction of the value to `V` is `φ(s)`. That property pins the map down
independently of the construction, so consumers should use only the property.

`AlgebraicGeometry.Scheme.Modules` is a `def` whose `Hom`, `Category`, `Abelian` and `HasLimits`
instances are separate declarations, and `AlgebraicGeometry.Scheme.ringCatSheaf` has type
`TopCat.Sheaf RingCat ↑X.toPresheafedSpace`, which is only definitionally — not reducibly —
`Sheaf (Opens.grothendieckTopology ↥X) RingCat`. Terms mixing `X.Modules` with the generic
`SheafOfModules X.ringCatSheaf` therefore fail to elaborate at the transparency instance search
and `rw` use. `AlgebraicGeometry.SheafOfModules.Submodule.toModules` and `unitModule` below are
the two transports that keep every statement in this file on one side of that wall; a
construction stated across it, such as the identification of the embedded kernel of a morphism
with its categorical kernel, does not elaborate without relaxing transparency and so is not
given here.

## References

* [Stacks Project, Tag 01PQ](https://stacks.math.columbia.edu/tag/01PQ)
* [Stacks Project, Tag 01YB](https://stacks.math.columbia.edu/tag/01YB)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.IdealPower
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace DCAG.LocalCohomology

open DCAG.Ample (unitModule)

noncomputable section

/-! ### The ideal-power systems and the open complement -/

/-- The open complement `X \ V(I)` of the support of an ideal sheaf. -/
public def idealComplement {X : Scheme.{u}} (I : X.IdealSheafData) : X.Opens :=
  ⟨(I.support : Set X)ᶜ, I.support.2.isOpen_compl⟩

end

end DCAG.LocalCohomology

end
