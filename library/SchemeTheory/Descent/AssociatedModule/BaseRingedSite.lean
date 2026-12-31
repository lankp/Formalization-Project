/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/BaseRingedSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.Grp.AB
public import SchemeTheory.Descent.AssociatedModule.RingedSite
public import SchemeTheory.Descent.AssociatedModule.PresheafPullback
public import SchemeTheory.Descent.AssociatedModule.Functor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.RingedTopos
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness

/-!
# The ringed Zariski site of a scheme

The opens of a scheme `S`, with the Zariski topology and the structure sheaf, form the ringed site
`(S_Zar, 𝒪_S)`. Abelian presheaves on the big site over `S` for each of the Zariski, étale, smooth,
syntomic and fppf topologies have a sheafification.

## Main definitions

* `AlgebraicGeometry.Scheme.zariskiRingedTopos` and `AlgebraicGeometry.Scheme.zariskiRingedSite`:
  the ringed topos and the ringed site `(S_Zar, 𝒪_S)`.

## References

* [Stacks Project, Tag 070R](https://stacks.math.columbia.edu/tag/070R)
* [Stacks Project, Tag 070U](https://stacks.math.columbia.edu/tag/070U)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The ringed topos `(S_Zar, 𝒪_S)` of a scheme `S`, given by the opens of `S` with the Zariski
topology and the structure sheaf. -/
def Scheme.zariskiRingedTopos (S : Scheme.{u}) : RingedTopos.{u, u, u} where
  C := S.Opens
  J := Opens.grothendieckTopology ↥S
  O := S.sheaf

/-- The structure sheaf of `(S_Zar, 𝒪_S)` is that of `S`. -/
@[simp]
theorem Scheme.zariskiRingedTopos_O (S : Scheme.{u}) :
    S.zariskiRingedTopos.O = S.sheaf := rfl

/-- The ringed site `(S_Zar, 𝒪_S)` of a scheme `S`. It is an abbreviation, so that the instances
for sheaves of modules on the site of opens are found. -/
abbrev Scheme.zariskiRingedSite (S : Scheme.{u}) : RingedSite.{u, u, u} where
  C := S.Opens
  J := Opens.grothendieckTopology ↥S
  O := S.sheaf

/-- The structure sheaf of `(S_Zar, 𝒪_S)` is that of `S`. -/
@[simp]
theorem Scheme.zariskiRingedSite_O (S : Scheme.{u}) :
    S.zariskiRingedSite.O = S.sheaf := rfl

end AlgebraicGeometry

namespace AlgebraicGeometry.BigFppfOver

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Abelian presheaves on the big site over `S` have a sheafification, for each of the five
topologies. -/
instance hasWeakSheafify_baseOverTopology (τ : SiteKind) :
    HasWeakSheafify (baseOverTopology B S hS τ) AddCommGrpCat.{u} :=
  hasWeakSheafify B S hS τ

/-- The weak equivalences of abelian presheaves on the big site over `S` are the locally
bijective morphisms, for each of the five topologies. -/
instance wEqualsLocallyBijective_baseOverTopology (τ : SiteKind) :
    (baseOverTopology B S hS τ).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  wEqualsLocallyBijective B S hS τ

end AlgebraicGeometry.BigFppfOver

end
