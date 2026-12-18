/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Functors

/-!
# The comparison maps of base change: composition of derived pullbacks, projection map

The composition isomorphism of derived pullbacks `L f^* ∘ L g^* ≅ L (f ≫ g)^*` and the
projection map `Rf_* E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^* K)` for algebraic spaces, as verbatim copies of
AxiomMath's definitions (listed below).  The AxiomMath modules defining them are outside the
`FourierMukaiSpaces` import list, so the second tier keeps these copies; they are removed when the
copies become unnecessary (the merge of the tiers, or AxiomMath's definitions in their place).
Each copy is definitionally equal to the AxiomMath one: in a file importing in addition the
AxiomMath modules `Spaces.Morphisms.PseudoCoherent.DerivedPullbackCompositionAgree` and
`Spaces.SmallEtaleDerivedProjectionFormula`, `moduleCompIso f g =
smallEtaleDerivedModulePullbackCompIso B S hS f g` and `projectionFormulaMap f E K =
smallEtaleProjectionFormulaMap B S hS f E K` hold by `rfl`.

* `modulesCompTransport` — AxiomMath definition (body copied):
  `AlgebraicGeometry.Space.pullbackModulesCompTransport`; AxiomMath file:
  `Spaces/SmallEtaleDerivedModuleAdjunction.lean`
* `derivedPullbackIsoOfModulesIso` — AxiomMath definition (body copied):
  `Stacks.Cohomology.DerivedPullbackCompositionOfToposHom.derivedPullbackIsoOfPullbackModulesIso`
  (at small étale topoi); AxiomMath file:
  `CategoryTheory/Sites/Cohomology/DerivedPullback/PullbackModulesIsoDerivedPullback.lean`
* `moduleCompIso` — AxiomMath definition (body copied):
  `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso`; AxiomMath file:
  `Spaces/SmallEtaleDerivedModuleAdjunction.lean`
* `projectionFormulaMap` — AxiomMath definition (body copied):
  `AlgebraicGeometry.Space.smallEtaleProjectionFormulaMap` (= `CategoryTheory.adjunctionTensorMap`
  at Stacks 07A4); AxiomMath file: `Spaces/SmallEtaleDerivedProjectionFormula.lean`,
  `CategoryTheory/Adjunction/ProjectionFormulaMap.lean`

**Spelling.**  All definitions here are elaborated, like `results/STACKS_POLICY.md`, in the
instance environment of `FourierMukaiSpaces` (`SheafOfModules.instAbelian`), and use the
`FourierMukaiSpaces` names `Spaces.D`, `Spaces.pull` (`= smallEtaleDerivedModulePullback`),
`Spaces.push` (`= smallEtaleDerivedModulePushforward`), `Spaces.tensor`, `Spaces.tensorObj` and
`Spaces.pullPushAdj` (`= smallEtaleDerivedAdjunction`), each an abbreviation or definition whose
body is the AxiomMath declaration.  (Mixing the two instance environments inside a `mateEquiv`
makes the kernel unfold AxiomMath's derived categories; see `FourierMukai/BaseChange/Cube.lean`.)

(paths relative to `StacksFrontier/AlgebraicGeometry/` or `StacksFrontier/`, AxiomMath commit
`f56a316`.)
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open Stacks.Cohomology.DerivedPullbackOfToposHom
open Stacks.Cohomology.DerivedPullbackCompositionOfToposHom
open Stacks.Cohomology.DerivedPushforward (derivedPushforward pushforwardOnHomotopy)
open scoped CategoryTheory.Prod

namespace RelativeFM.Spaces.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Bodies

variable {B S hS} {X Y Z : AlgebraicSpaces B S hS}

/-- The body of AxiomMath's `AlgebraicGeometry.Space.pullbackModulesCompTransport B S hS f g`
(`Spaces/SmallEtaleDerivedModuleAdjunction.lean`), with AxiomMath's abbreviation
`smallEtaleRingedToposHomComp B S hS f g` written out by its body `RingedToposHom.comp … g f`. -/
def modulesCompTransport (f : X ⟶ Y) (g : Y ⟶ Z) :
    Stacks.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
        (X := smallEtaleRingedTopos B S hS X)
        (Y := smallEtaleRingedTopos B S hS Z)
        (RingedToposHom.comp (X := smallEtaleRingedTopos B S hS X)
          (Y := smallEtaleRingedTopos B S hS Y) (Z := smallEtaleRingedTopos B S hS Z)
          (smallEtaleRingedToposHom B S hS g) (smallEtaleRingedToposHom B S hS f)).toModulesHom ≅
      Stacks.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
        (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Z)
        (smallEtaleRingedToposHom B S hS (f ≫ g)).toModulesHom :=
  (RingedToposHom.pullbackAdjPushforwardModules (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Z)
      (RingedToposHom.comp (X := smallEtaleRingedTopos B S hS X)
        (Y := smallEtaleRingedTopos B S hS Y) (Z := smallEtaleRingedTopos B S hS Z)
        (smallEtaleRingedToposHom B S hS g) (smallEtaleRingedToposHom B S hS f))).leftAdjointUniq
    ((RingedToposHom.pullbackAdjPushforwardModules (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Z) (smallEtaleRingedToposHom B S hS (f ≫ g))).ofNatIsoRight
        (pushforwardModulesCompTransport B S hS f g).symm)

/-- The body of AxiomMath's
`Stacks.Cohomology.DerivedPullbackCompositionOfToposHom.derivedPullbackIsoOfPullbackModulesIso`
(`CategoryTheory/Sites/Cohomology/DerivedPullback/PullbackModulesIsoDerivedPullback.lean`), at the
small étale ringed topoi of two algebraic spaces. -/
def derivedPullbackIsoOfModulesIso
    {φ ψ : RingedToposHom (smallEtaleRingedTopos B S hS X) (smallEtaleRingedTopos B S hS Y)}
    [(pullbackOnHomotopy φ).HasLeftDerivedFunctor
      (quasiIsoTarget (Y := smallEtaleRingedTopos B S hS Y))]
    [(pullbackOnHomotopy ψ).HasLeftDerivedFunctor
      (quasiIsoTarget (Y := smallEtaleRingedTopos B S hS Y))]
    (e : φ.toModulesHom.pullbackModules ≅ ψ.toModulesHom.pullbackModules) :
    derivedPullback (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y) φ ≅
      derivedPullback (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
        ψ :=
  Functor.leftDerivedNatIso
    (derivedPullback (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y) φ)
    (derivedPullback (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y) ψ)
    (derivedPullbackComparison φ) (derivedPullbackComparison ψ)
    (quasiIsoTarget (Y := smallEtaleRingedTopos B S hS Y))
    (Functor.isoWhiskerRight
      (@Stacks.Homology.mapHomotopyCategoryIso _ _ _ _ _ _ _ _
        (RingedToposHom.pullbackModules_additive φ) (RingedToposHom.pullbackModules_additive ψ)
        e (ComplexShape.up ℤ))
      DerivedCategory.Qh)

/-- The body of AxiomMath's `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso B S hS
f g` (Stacks 0D6D; `Spaces/SmallEtaleDerivedModuleAdjunction.lean`), with
`derivedPullbackIsoOfPullbackModulesIso` and `pullbackModulesCompTransport` written out by their
bodies (`derivedPullbackIsoOfModulesIso`, `modulesCompTransport`). -/
def moduleCompIso (f : X ⟶ Y) (g : Y ⟶ Z) : pull g ⋙ pull f ≅ pull (f ≫ g) :=
  derivedPullbackCompIso (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
      (Z := smallEtaleRingedTopos B S hS Z) (smallEtaleRingedToposHom B S hS f)
      (smallEtaleRingedToposHom B S hS g) ≪≫
    derivedPullbackIsoOfModulesIso
      (φ := RingedToposHom.comp (X := smallEtaleRingedTopos B S hS X)
        (Y := smallEtaleRingedTopos B S hS Y) (Z := smallEtaleRingedTopos B S hS Z)
        (smallEtaleRingedToposHom B S hS g) (smallEtaleRingedToposHom B S hS f))
      (ψ := smallEtaleRingedToposHom B S hS (f ≫ g)) (modulesCompTransport f g)

/-- The body of AxiomMath's `AlgebraicGeometry.Space.smallEtaleProjectionFormulaMap B S hS f E K`
(`Spaces/SmallEtaleDerivedProjectionFormula.lean`): AxiomMath's
`CategoryTheory.adjunctionTensorMap (smallEtaleDerivedModuleAdjunction B S hS f)
(Functor.uncurry.obj (smallEtaleDerivedTensor B S hS Y))
(Functor.uncurry.obj (smallEtaleDerivedTensor B S hS X)) (smallEtaleDerivedPullbackTensorIso f).hom
E K`, with `adjunctionTensorMap` (`CategoryTheory/Adjunction/ProjectionFormulaMap.lean`) written out
by its body `adj.homEquiv _ _ (α.app (R.obj G, H) ≫ B.map (adj.counit.app G ×ₘ 𝟙 (L.obj H)))` and
`smallEtaleDerivedModuleAdjunction B S hS f` by the same body as `smallEtaleDerivedAdjunction`.
The projection map `Rf_* E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^* K)` (Stacks 08IN). -/
def projectionFormulaMap (f : X ⟶ Y) (E : D B S hS X) (K : D B S hS Y) :
    tensorObj ((push f).obj E) K ⟶ (push f).obj (tensorObj E ((pull f).obj K)) :=
  (pullPushAdj f).homEquiv _ _
    ((smallEtaleDerivedPullbackTensorIso f).hom.app ((push f).obj E, K) ≫
      (Functor.uncurry.obj (tensor X)).map ((pullPushAdj f).counit.app E ×ₘ 𝟙 ((pull f).obj K)))

end Bodies

end RelativeFM.Spaces.BaseChange
