/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleRingedSiteHomGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Preliminaries.ModulesOnSites.LocallyRingedSites.MorphismsGeneral
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleToposMorphism

/-!
# The morphism of ringed sites `S_étale ⟶ S_Zar`

The inclusion of the small Zariski site of a scheme `S` into its small étale site defines a morphism
of sites, and with the comparison of the structure sheaves a morphism of ringed sites
`ε : (S_étale, 𝒪) ⟶ (S_Zar, 𝒪_S)`.

## Main definitions

* `AlgebraicGeometry.SmallEtale.toZariskiRingedSiteHom`: the morphism of ringed sites `ε`.

## Main results

* `AlgebraicGeometry.SmallEtale.opensToSmallEtale_isMorphismOfSites`: the inclusion of the small
  Zariski site into the small étale site defines a morphism of sites.

## References

* [Stacks Project, Tag 03AD](https://stacks.math.columbia.edu/tag/03AD)
* [Stacks Project, Tag 00X5](https://stacks.math.columbia.edu/tag/00X5)
* [Stacks Project, Tag 00XC](https://stacks.math.columbia.edu/tag/00XC)
* [Stacks Project, Tag 070R](https://stacks.math.columbia.edu/tag/070R)
* [Stacks Project, Tag 08H7](https://stacks.math.columbia.edu/tag/08H7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The inclusion of the small Zariski site of `S` into its small étale site defines a morphism
of sites, for sheaves with values in the universe of the sections of the structure sheaves. -/
instance opensToSmallEtale_isMorphismOfSites :
    IsMorphismOfSites.{u} (opensToSmallEtale B S hS)
      (Opens.grothendieckTopology ↥S) (topology B S hS) where
  __ := isContinuous_opensToSmallEtale B S hS
  hasExactLeftAdjoint := ⟨toposInverseImage B S hS, ⟨toposAdjunction B S hS⟩, inferInstance⟩

/-- The morphism of ringed sites `ε : (S_étale, 𝒪) ⟶ (S_Zar, 𝒪_S)`. -/
@[stacks 08H7]
def toZariskiRingedSiteHom :
    RingedSite.HomGeneral (smallEtaleRingedSite B S hS) S.zariskiRingedSite where
  u := opensToSmallEtale B S hS
  isMorphismOfSites := opensToSmallEtale_isMorphismOfSites B S hS
  fsharp := commRingStructureMap B S hS

/-- The underlying functor of `toZariskiRingedSiteHom` is `opensToSmallEtale`. -/
@[simp]
theorem toZariskiRingedSiteHom_u :
    (toZariskiRingedSiteHom B S hS).u = opensToSmallEtale B S hS := rfl

/-- The structure map of `toZariskiRingedSiteHom` is `commRingStructureMap`. -/
@[simp]
theorem toZariskiRingedSiteHom_fsharp :
    (toZariskiRingedSiteHom B S hS).fsharp = commRingStructureMap B S hS := rfl

/-! ### Sheafification on the sites of the ringed topoi -/

/-- Abelian presheaves on the site of the ringed topos of the small étale site have a
sheafification. -/
instance hasWeakSheafify_ringedTopos_J :
    HasWeakSheafify (ringedTopos B S hS).J AddCommGrpCat.{u} :=
  (inferInstance : HasWeakSheafify (topology B S hS) AddCommGrpCat.{u})

/-- The weak equivalences of abelian presheaves on the site of the ringed topos of the small
étale site are the locally bijective morphisms. -/
instance wEqualsLocallyBijective_ringedTopos_J :
    (ringedTopos B S hS).J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
  (inferInstance : (topology B S hS).WEqualsLocallyBijective AddCommGrpCat.{u})

/-- Abelian presheaves on the site of the ringed topos of `smallEtaleRingedSite` have a
sheafification. -/
instance hasWeakSheafify_toRingedTopos_addCommGrpCat :
    HasWeakSheafify (smallEtaleRingedSite B S hS).toRingedTopos.J AddCommGrpCat.{u} :=
  (inferInstance : HasWeakSheafify (topology B S hS) AddCommGrpCat.{u})

/-- The weak equivalences of abelian presheaves on the site of the ringed topos of
`smallEtaleRingedSite` are the locally bijective morphisms. -/
instance wEqualsLocallyBijective_toRingedTopos_addCommGrpCat :
    (smallEtaleRingedSite B S hS).toRingedTopos.J.WEqualsLocallyBijective
      AddCommGrpCat.{u} :=
  (inferInstance : (topology B S hS).WEqualsLocallyBijective AddCommGrpCat.{u})

end SmallEtale

end AlgebraicGeometry

end
