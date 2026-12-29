/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/SiteEquivalenceTensorAnyUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.TopologiesOnSchemes.SiteEquivalenceTensor

/-!
# Reindexing along an equivalence of ringed sites of different sizes and the tensor product

Let `e : C' ≌ C` be an equivalence of sites, where `C` and `C'` live in independent object and
morphism universes, and let `𝒪` be a sheaf of commutative rings on `(C, J)`. The reindexing
`DCAG.SheafOfModules.reindexEquivalence` carries the tensor product sheaf of Stacks 01CA to the
tensor product sheaf: `(𝓕 ⊗_𝒪 𝓖)|_{C'} ≅ 𝓕|_{C'} ⊗_{𝒪|_{C'}} 𝓖|_{C'}`.

Here `C` lives in the universes `u, v` and `C'` in independent universes `u', v'`.

## Main definitions

* `DCAG.SheafOfModules.reindexRingedSiteHomAnyUniverse`: `e.inverse` as a morphism of ringed
  sites from the reindexed ringed site to the given one.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v' w

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- The structure sheaf of commutative rings transported along an equivalence of sites
`e : C' ≌ C` between categories of independent sizes: the direct image of `𝒪` under
`e.functor`. -/
abbrev reindexCommRingAnyUniverse {C' : Type u'} [Category.{v'} C']
    (J' : GrothendieckTopology C') [J'.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    (e : C' ≌ C) [e.functor.IsContinuous J' J] [e.inverse.IsContinuous J J']
    (O : Sheaf J CommRingCat.{w}) : Sheaf J' CommRingCat.{w} :=
  (e.functor.sheafPushforwardContinuous CommRingCat.{w} J' J).obj O

/-- The reindexed site, with the transported structure sheaf, as a ringed site in the universes
of `C'`. -/
abbrev reindexRingedSiteAnyUniverse {C' : Type u'} [Category.{v'} C']
    (J' : GrothendieckTopology C') [J'.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    (e : C' ≌ C) [e.functor.IsContinuous J' J] [e.inverse.IsContinuous J J']
    (O : Sheaf J CommRingCat.{w}) : AlgebraicGeometry.RingedSite.{u', v', w} where
  C := C'
  J := J'
  O := reindexCommRingAnyUniverse J' e O

/-- The structure map of the inverse of an equivalence of ringed sites of independent sizes, on
sheaves of commutative rings: the counit of `e` read on `𝒪`. -/
def reindexBackSharpCommAnyUniverse {C' : Type u'} [Category.{v'} C']
    (J' : GrothendieckTopology C') [J'.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    (e : C' ≌ C) [e.functor.IsContinuous J' J] [e.inverse.IsContinuous J J']
    (O : Sheaf J CommRingCat.{w}) :
    O ⟶ (e.inverse.sheafPushforwardContinuous CommRingCat.{w} J J').obj
      (reindexCommRingAnyUniverse J' e O) :=
  ObjectProperty.homMk (Functor.whiskerRight (NatTrans.op e.counit) O.obj)

/-- **Reindexing along an equivalence of sites of independent sizes, as a morphism of ringed
sites.** The functor is `e.inverse` and the structure map is
`DCAG.SheafOfModules.reindexBackSharpCommAnyUniverse`. -/
def reindexRingedSiteHomAnyUniverse {C' : Type u'} [Category.{v'} C']
    (J' : GrothendieckTopology C') [J'.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    (e : C' ≌ C) [e.functor.IsContinuous J' J] [e.inverse.IsContinuous J J']
    (O : Sheaf J CommRingCat.{w}) [hmos : _root_.IsMorphismOfSites.{w} e.inverse J J'] :
    AlgebraicGeometry.RingedSite.HomGeneral (reindexRingedSiteAnyUniverse J' e O)
      (siteRingedSite J O) where
  u := e.inverse
  isMorphismOfSites := hmos
  fsharp := reindexBackSharpCommAnyUniverse J' e O

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The underlying functor of `DCAG.SheafOfModules.reindexRingedSiteHomAnyUniverse` is
`e.inverse`. -/
@[simp]
theorem reindexRingedSiteHomAnyUniverse_u {C' : Type u'} [Category.{v'} C']
    (J' : GrothendieckTopology C') [J'.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    (e : C' ≌ C) [e.functor.IsContinuous J' J] [e.inverse.IsContinuous J J']
    (O : Sheaf J CommRingCat.{w}) [_root_.IsMorphismOfSites.{w} e.inverse J J'] :
    (reindexRingedSiteHomAnyUniverse J' e O).u = e.inverse := rfl

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The structure map of `DCAG.SheafOfModules.reindexRingedSiteHomAnyUniverse` is
`DCAG.SheafOfModules.reindexBackSharpCommAnyUniverse`. -/
@[simp]
theorem reindexRingedSiteHomAnyUniverse_fsharp {C' : Type u'} [Category.{v'} C']
    (J' : GrothendieckTopology C') [J'.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    (e : C' ≌ C) [e.functor.IsContinuous J' J] [e.inverse.IsContinuous J J']
    (O : Sheaf J CommRingCat.{w}) [_root_.IsMorphismOfSites.{w} e.inverse J J'] :
    (reindexRingedSiteHomAnyUniverse J' e O).fsharp = reindexBackSharpCommAnyUniverse J' e O :=
  rfl

end DCAG.SheafOfModules

end
