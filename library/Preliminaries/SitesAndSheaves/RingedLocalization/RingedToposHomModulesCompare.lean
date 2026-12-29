/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/RingedLocalization/RingedToposHomModulesCompare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModules
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.AdjunctionForget
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModulesComparison

/-!
# The two four-field readings of a morphism of ringed topoi are the same

A morphism of ringed topoi in the sense of Stacks 01D3 part (2), an
`AlgebraicGeometry.RingedToposHom`, carries two fields: the morphism of topoi and the
direct-image form `f♯ : O_D ⟶ f_*O_C` of the structure map, at the level of sheaves of
*commutative* rings. The modules development is built over a four-field structure,
`DCAG.Sheaves.RingedToposModules.RingedToposHom`, which works at the level of sheaves of rings
and stores both forms of the structure map together with the equation making them adjunct.

The passage from the first to the second has been written twice, in two different places and by
two different routes:

* `AlgebraicGeometry.RingedToposHom.toModulesHom` takes the inverse-image form to be the adjunct
  `fSharpInverseImageRing` of the `RingCat`-level `f♯` under the ring-level adjunction `f⁻¹ ⊣ f_*`
  of Stacks 00YV;
* `AlgebraicGeometry.RingedToposHom.toRingedToposModulesHom` takes it to be
  `ringFsharpInverseImage`, the `forget₂ CommRingCat RingCat`-image of the `CommRingCat`-level
  inverse-image form `fSharpInverseImage`, and then obtains the direct-image form from it by the
  same ring-level adjunction.

Both files record that the two agree only as a remark, the docstring of `fSharpInverseImageRing`
saying outright that "the identification of the two is not needed here and is not recorded".
This file records it. The identification matters because the comparison isomorphism
`AlgebraicGeometry.RingedToposHom.pullbackModulesViaComparisonIso` between the two pullbacks of
sheaves of modules is an `CategoryTheory.Adjunction.leftAdjointUniq`, which has no description on
sections; with the two morphisms of ringed topoi *equal*, that comparison is an
`CategoryTheory.eqToIso` and is therefore transparent on sections.

## Main results

* `AlgebraicGeometry.RingedToposHom.ringFsharp_eq_fSharpRing`: the two direct-image forms agree.
* `AlgebraicGeometry.RingedToposHom.pullbackModulesViaComparisonIso_eq_eqToIso`: the comparison
  isomorphism of the two pullbacks of sheaves of modules is the `eqToIso` of that equality, which
  is what makes it computable on sections.

## Implementation notes

The whole content is the compatibility of the adjunction `f⁻¹ ⊣ f_*` for sheaves of commutative
rings with the one for sheaves of rings, which is already available on underlying sheaves of sets
as `AlgebraicGeometry.RingedToposHom.fSharpInverseImage_forget_homEquiv`. So the two
inverse-image forms are compared through
`CategoryTheory.sheafCompose _ (CategoryTheory.forget RingCat)`, which is faithful: on underlying
sheaves of sets both are the adjunct of one and the same map, by
`AlgebraicGeometry.RingedToposHom.fSharpInverseImageRing_adjunct` on one side and
`fSharpInverseImage_forget_homEquiv` on the other. The two remaining fields then come for free:
the direct-image forms are the adjuncts of equal maps, and the adjunctness field is a `Prop`.

## References

* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules

namespace AlgebraicGeometry.RingedToposHom

universe v u w v' u' w'

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]

/-- **The two direct-image forms of the structure map agree**, at the level of sheaves of rings:
both are the adjunct, under the ring-level adjunction `f⁻¹ ⊣ f_*`, of the one inverse-image form
of `fSharpInverseImageRing_eq_ringFsharpInverseImage`. -/
theorem ringFsharp_eq_fSharpRing (f : RingedToposHom X Y) :
    f.ringFsharp = f.fSharpRing :=
  (congrArg ((ringImageAdjunction f.toToposHom).homEquiv
      (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    f.fSharpInverseImageRing_eq_ringFsharpInverseImage.symm).trans
    (((ringImageAdjunction f.toToposHom).homEquiv
      (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).apply_symm_apply f.fSharpRing)

end AlgebraicGeometry.RingedToposHom

end
