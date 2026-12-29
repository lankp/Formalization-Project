/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/FinitePresentationOnSiteOfIsFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesId
public import Preliminaries.ModulesOnSites.Stacks.CoherentLocallyNoetherian
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationOnSiteUniverses
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationOnSitePullbackModules

/-!
# From Mathlib's finite presentation to finite presentation on the site

On a ringed topos whose slices admit sheafification, a sheaf of modules of finite presentation in
the sense of Mathlib (`SheafOfModules.IsFinitePresentation`, a finite presentation on the members
of a covering of the final object) is of finite presentation on the site in the sense of
Stacks 03DL(7) (`SheafOfModules.IsFinitePresentationOnSite`, a finite presentation on a covering of
every object). It is its own pullback along the identity, to which Stacks 03DO applies.
-/

@[expose] public section

open CategoryTheory

universe v u w

namespace DCAG.Sheaves.FinitePresentation

open DCAG.Sheaves.RingedToposModules

/-- **Finite presentation in the sense of Mathlib is finite presentation on the site**,
Stacks 03DL(7), on a ringed topos whose slices admit sheafification. -/
theorem isFinitePresentationOnSite_of_isFinitePresentation
    {X : _root_.AlgebraicGeometry.RingedTopos.{v, u, w}}
    [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [X.J.HasSheafCompose (forget RingCat.{w})]
    [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
    [HasWeakSheafify X.J AddCommGrpCat.{w}]
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ U : X.C, HasWeakSheafify (X.J.over U) AddCommGrpCat.{w}]
    [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) [F.IsFinitePresentation] :
    F.IsFinitePresentationOnSite :=
  SheafOfModules.IsFinitePresentationOnSite.of_iso
    ((Adjunction.leftAdjointUniq (pullbackAdjPushforwardModules (RingedToposHom.id X))
      (Adjunction.id.ofNatIsoRight (pushforwardModulesIdIso X).symm)).app F)
    (pullbackModules_isFinitePresentationOnSite_of_isFinitePresentation (RingedToposHom.id X) F)

end DCAG.Sheaves.FinitePresentation

end
