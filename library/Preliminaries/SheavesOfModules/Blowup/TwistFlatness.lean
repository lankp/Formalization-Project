/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/TwistFlatness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.KFlatResolvingDatum
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import Preliminaries.SheavesOfModules.Flat.Stalk
public import SchemeTheory.Divisors.TwistDegreeOne

/-!
# Invertible sheaves of modules are flat, and the twists on the affine blowup

An invertible sheaf of modules on a ringed space is flat. Flatness is a condition on stalks
(Tag 05NE), and the stalk of an invertible sheaf of modules is an invertible module over the
stalk of the structure sheaf, hence finitely generated projective, hence flat.

Applied to the affine blowup `DCAG.Blowup.blowUpSpec I = Proj (reesGrading I)`, whose twists
`𝒪(q)` are invertible because the Rees algebra is generated in degree one, this says that every
twist on the affine blowup is a flat `𝒪`-module. A flat module placed in a single degree is a
K-flat complex by Tag 06YQ, so the single complex `𝒪(q)[0]` is K-flat as well; that is the form
in which the twists enter a derived pullback along the structure morphism of the blowup.

## Main results

* `DCAG.SheafOfModules.isFlat_of_isInvertible`: an invertible sheaf of modules on a ringed
  space is flat.

## Implementation notes

The `𝒪_{X,x}`-module structure on a module stalk of Tag 01CB exists in two copies: the one built
by hand in
`library/Preliminaries/SheavesOfModules/Category/ModuleCat/Sheaf/TensorStalkRingedSpace.lean`, which
the
invertibility of the stalks is stated over, and Mathlib's, which the stalk criterion for flatness
is stated over. They are equal, both being pinned down by `germ (r • m) = germ r • germ m`; that
equality is `DCAG.SheafOfModules.stalkModule_eq` and it is the only step of
`isFlat_of_isInvertible` beyond the two inputs.

## References

* [Stacks Project, Tag 05NE](https://stacks.math.columbia.edu/tag/05NE)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

/-- **An invertible sheaf of modules on a ringed space is flat.** By Tag 05NE flatness is the
stalkwise condition, and by Tag 0B8K the stalk `L_x` of an invertible `L` is an invertible
`𝒪_{X,x}`-module, hence finitely generated projective and therefore flat. -/
theorem isFlat_of_isInvertible {X : AlgebraicGeometry.RingedSpace.{u, u}}
    (L : _root_.SheafOfModules.{u} (structureSheafRing X))
    (hL : IsInvertible X.presheaf (structureSheafRing X).property L) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf) L := by
  refine (AlgebraicGeometry.SheafOfModules.isFlat_iff_stalk_flat
    (X := X.carrier) (O := X.sheaf) L).2 fun x => ?_
  have := hL
  have hflat : @Module.Flat _ _ _ _ (TensorStalkRingedSpace.stalkModule X L.val x) :=
    have := module_invertible_grpStalk X L x
    inferInstance
  rw [stalkModule_eq X L.val x] at hflat
  exact hflat

end DCAG.SheafOfModules

end
