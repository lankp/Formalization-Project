/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraPushforward/Specification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraPushforward.TransportedAddition

/-!
# Direct images of sheaves of sets and sections
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

open AlgebraicGeometry DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

namespace DCAG.Sheaves.GradedAlgebraPushforward

universe u u' v v' w w' x x'

/-- A global section of a sheaf of modules, as a morphism from the terminal sheaf of sets. -/
noncomputable def moduleSectionSheafMap
    {X : RingedTopos.{v, u, w}}
    [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
    (M : SheafOfModules ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O))
    (s : M.sections) :
    (⊤_ (Sheaf X.J (Type w))) ⟶ DCAG.underlyingModuleSheaf X.J M := by
  refine ObjectProperty.homMk { app := fun U ↦ ?_, naturality := ?_ }
  · exact ↾fun _ ↦ s.eval U
  · intro U V g
    ext z
    change s.eval V = M.val.map g (s.eval U)
    exact (PresheafOfModules.sections_property s g).symm

/-- The constant sheaf on a point is the terminal sheaf of sets. -/
noncomputable def terminalPUnitIso {X : RingedTopos.{v, u, w}} :
    Sheaf.terminal X.J Types.isTerminalPUnit ≅ ⊤_ (Sheaf X.J (Type w)) :=
  (Sheaf.isTerminalTerminal X.J Types.isTerminalPUnit).uniqueUpToIso
    (terminalIsTerminal (C := Sheaf X.J (Type w)))

/-- The global section of a morphism from the terminal sheaf of sets. -/
noncomputable def sectionOfUnderlyingMap
    {X : RingedTopos.{v, u, w}}
    [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
    (M : SheafOfModules ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O))
    (s : (⊤_ (Sheaf X.J (Type w))) ⟶
      DCAG.underlyingModuleSheaf X.J M) : M.sections := by
  let T : Sheaf X.J (Type w) := Sheaf.terminal X.J Types.isTerminalPUnit
  let η : T ⟶ ⊤_ (Sheaf X.J (Type w)) := (terminalPUnitIso (X := X)).hom
  refine PresheafOfModules.sectionsMk (fun U ↦
    (η ≫ s).hom.app U (by dsimp [T, Sheaf.terminal]; exact PUnit.unit)) ?_
  intro U V g
  let tU : T.obj.obj U := by dsimp [T, Sheaf.terminal]; exact PUnit.unit
  let tV : T.obj.obj V := by dsimp [T, Sheaf.terminal]; exact PUnit.unit
  have hn := congrArg (fun h ↦ (ConcreteCategory.hom h) tU)
    ((η ≫ s).hom.naturality g)
  simp only [CategoryTheory.comp_apply] at hn
  change (DCAG.underlyingModuleSheaf X.J M).obj.map g
      ((η ≫ s).hom.app U tU) =
    (η ≫ s).hom.app V tV
  simpa [T, Sheaf.terminal, tU, tV] using hn.symm

/-- `sectionOfUnderlyingMap` is a right inverse of `moduleSectionSheafMap`. -/
lemma moduleSectionSheafMap_sectionOfUnderlyingMap
    {X : RingedTopos.{v, u, w}}
    [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
    (M : SheafOfModules ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O))
    (s : (⊤_ (Sheaf X.J (Type w))) ⟶
      DCAG.underlyingModuleSheaf X.J M) :
    moduleSectionSheafMap M (sectionOfUnderlyingMap M s) = s := by
  ext U x
  let e := terminalPUnitIso (X := X)
  have hcomp (z : (⊤_ (Sheaf X.J (Type w))).obj.obj U) :
      e.hom.hom.app U (e.inv.hom.app U z) = z := by
    have h := congrArg
      (fun k ↦ (ConcreteCategory.hom (k.hom.app U)) z) e.inv_hom_id
    change (e.inv.hom.app U ≫ e.hom.hom.app U) z = z at h
    simpa only [CategoryTheory.comp_apply] using h
  have hx : x = e.hom.hom.app U PUnit.unit := by
    have : Subsingleton ((Sheaf.terminal X.J Types.isTerminalPUnit).obj.obj U) := by
      change Subsingleton PUnit
      infer_instance
    calc
      x = e.hom.hom.app U (e.inv.hom.app U x) := (hcomp x).symm
      _ = e.hom.hom.app U PUnit.unit := congrArg (e.hom.hom.app U) (Subsingleton.elim _ _)
  subst x
  have heta : e.hom = (terminalIsTerminal (C := Sheaf X.J (Type w))).from
      (Sheaf.terminal X.J Types.isTerminalPUnit) :=
    (terminalIsTerminal (C := Sheaf X.J (Type w))).hom_ext _ _
  exact (congrArg (fun φ ↦ (moduleSectionSheafMap M (sectionOfUnderlyingMap M s)).hom.app U
    (φ.hom.app U PUnit.unit)) heta).trans
      (congrArg (fun φ ↦ s.hom.app U (φ.hom.app U PUnit.unit)) heta.symm)

/-- The direct image of sheaves of sets preserves products. -/
noncomputable def pushforwardProductIso
    {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
    [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
    [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
    (f : RingedToposHom X Y)
    (M N : Sheaf X.J (Type w)) :
    f.toToposHom.pushforward.obj (M ⨯ N) ≅
      f.toToposHom.pushforward.obj M ⨯ f.toToposHom.pushforward.obj N := by
  have : f.toToposHom.pushforward.IsRightAdjoint := f.toToposHom.adj.isRightAdjoint
  exact asIso (Limits.prodComparison f.toToposHom.pushforward M N)

/-- The direct image of sheaves of sets preserves the terminal object. -/
noncomputable def pushforwardTerminalIso
    {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
    [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
    [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
    (f : RingedToposHom X Y) :
    f.toToposHom.pushforward.obj (⊤_ (Sheaf X.J (Type w))) ≅
      ⊤_ (Sheaf Y.J (Type w')) := by
  have : f.toToposHom.pushforward.IsRightAdjoint := f.toToposHom.adj.isRightAdjoint
  exact asIso (Limits.terminalComparison f.toToposHom.pushforward)

/-- `pushforwardProductIso` respects the first projections. -/
@[reassoc]
lemma pushforwardProductIso_hom_fst
    {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
    [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
    [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
    (f : RingedToposHom X Y)
    (M N : Sheaf X.J (Type w)) :
    (pushforwardProductIso f M N).hom ≫ Limits.prod.fst =
      f.toToposHom.pushforward.map (Limits.prod.fst : M ⨯ N ⟶ M) := by
  simp [pushforwardProductIso]

/-- `pushforwardProductIso` respects the second projections. -/
@[reassoc]
lemma pushforwardProductIso_hom_snd
    {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
    [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
    [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
    (f : RingedToposHom X Y)
    (M N : Sheaf X.J (Type w)) :
    (pushforwardProductIso f M N).hom ≫ Limits.prod.snd =
      f.toToposHom.pushforward.map (Limits.prod.snd : M ⨯ N ⟶ N) := by
  simp [pushforwardProductIso]

end DCAG.Sheaves.GradedAlgebraPushforward
