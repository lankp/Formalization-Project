/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/BigSites/AbelianSheaves.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.LimitsOfSchemes.LimitUniverse.AffineTransitionLimit
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Preliminaries.SetTheory.EssentiallySmall
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.BaseChange
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSiteOver
public import SchemeTheory.TopologiesOnSchemes.Syntomic.BigSiteOver
public import SchemeTheory.TopologiesOnSchemes.ZariskiTopology.Sites

/-!
# Sheafification of abelian presheaves on the big sites

The category of schemes below a cardinal is essentially small, and so are its slices. Hence abelian
presheaves on the big Zariski, étale, smooth, syntomic and fppf sites over a scheme, with values in
the universe of the morphisms, have a sheafification, and a morphism becomes an isomorphism exactly
if it is locally bijective.

## Main results

* `AlgebraicGeometry.essentiallySmall_schemeBelow'`: schemes below a cardinal are essentially small.
* The instances `hasSheafify'` and `wEqualsLocallyBijective'` in the namespaces `BigZariskiOver`,
  `BigEtaleOver`, `BigSmoothOver`, `BigSyntomicOver` and `BigFppfOver`.

## Implementation notes

Mathlib's `hasSheafifyEssentiallySmallSite` and `WEqualsLocallyBijective.ofEssentiallySmall` are no
instances, as they would be tried on every site.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The category of schemes below a cardinal is essentially small. -/
instance essentiallySmall_schemeBelow' (κ : Cardinal.{u}) :
    EssentiallySmall.{u} (SchemeBelow κ) :=
  essentiallySmall_schemeBelow κ

namespace BigZariskiOver

/-- Abelian presheaves on the big Zariski site over `S` have a sheafification. -/
instance hasSheafify' (B : BigZariskiSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) :
    HasSheafify (BigZariskiOver.topology B S hS) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite.{u, u, u + 1, u + 1, u} _ _

/-- On the big Zariski site over `S` the morphisms of abelian presheaves that sheafification inverts
are the locally bijective ones. -/
instance wEqualsLocallyBijective' (B : BigZariskiSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) :
    (BigZariskiOver.topology B S hS).WEqualsLocallyBijective
      AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{u, u, u + 1, u + 1, u} _

end BigZariskiOver

namespace BigEtaleOver

/-- Abelian presheaves on the big étale site over `S` have a sheafification. -/
instance hasSheafify' (B : BigEtaleSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) :
    HasSheafify (BigEtaleOver.topology B S hS) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite.{u, u, u + 1, u + 1, u} _ _

/-- On the big étale site over `S` the morphisms of abelian presheaves that sheafification inverts
are the locally bijective ones. -/
instance wEqualsLocallyBijective' (B : BigEtaleSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) :
    (BigEtaleOver.topology B S hS).WEqualsLocallyBijective
      AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{u, u, u + 1, u + 1, u} _

end BigEtaleOver

namespace BigSmoothOver

/-- Abelian presheaves on the big smooth site over `S` have a sheafification. -/
instance hasSheafify' (B : BigSmoothSite.{u}) (S : Scheme.{u})
    (hS : S.size < B.cutoff) :
    HasSheafify (BigSmoothOver.topology B S hS) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite.{u, u, u + 1, u + 1, u} _ _

/-- On the big smooth site over `S` the morphisms of abelian presheaves that sheafification inverts
are the locally bijective ones. -/
instance wEqualsLocallyBijective' (B : BigSmoothSite.{u})
    (S : Scheme.{u}) (hS : S.size < B.cutoff) :
    (BigSmoothOver.topology B S hS).WEqualsLocallyBijective
      AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{u, u, u + 1, u + 1, u} _

end BigSmoothOver

namespace BigSyntomicOver

/-- Abelian presheaves on the big syntomic site over `S` have a sheafification. -/
instance hasSheafify' (B : BigSyntomicSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) :
    HasSheafify (BigSyntomicOver.topology B S hS) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite.{u, u, u + 1, u + 1, u} _ _

/-- On the big syntomic site over `S` the morphisms of abelian presheaves that sheafification
inverts are the locally bijective ones. -/
instance wEqualsLocallyBijective' (B : BigSyntomicSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) :
    (BigSyntomicOver.topology B S hS).WEqualsLocallyBijective
      AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{u, u, u + 1, u + 1, u} _

end BigSyntomicOver

namespace BigFppfOver

/-- Abelian presheaves on the big fppf site over `S` have a sheafification. -/
instance hasSheafify' (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) :
    HasSheafify (BigFppfOver.topology B S hS) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite.{u, u, u + 1, u + 1, u} _ _

/-- On the big fppf site over `S` the morphisms of abelian presheaves that sheafification inverts
are the locally bijective ones. -/
instance wEqualsLocallyBijective' (B : BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) :
    (BigFppfOver.topology B S hS).WEqualsLocallyBijective
      AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{u, u, u + 1, u + 1, u} _

end BigFppfOver

end AlgebraicGeometry
