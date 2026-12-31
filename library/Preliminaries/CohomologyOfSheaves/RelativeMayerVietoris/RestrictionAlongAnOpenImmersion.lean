/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/RelativeMayerVietoris/ShortComplexOfDirectImages.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace

/-!
# Restriction of modules along an open immersion of ringed spaces

For an open immersion $i : Z \to X$ of ringed spaces, $i^*$ is the functor which sends $\mathcal F$
to the sheaf $W \mapsto \mathcal F(i(W))$.

## Main definitions

* `DCAG.Cohomology.RelativeMayerVietoris.immRestrict`: the functor
  $\mathcal F \mapsto (W \mapsto \mathcal F(i(W)))$.
* `DCAG.Cohomology.RelativeMayerVietoris.immRestrictAdjunction`: it is left adjoint to $i_*$.
* `DCAG.Cohomology.RelativeMayerVietoris.immRestrictIsoPullback`: it is isomorphic to $i^*$.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.Cohomology.RelativeMayerVietoris

variable {X Z : RingedSpace.{u, u}}

variable (i : Z ⟶ X) [H : SheafedSpace.IsOpenImmersion i]

/-- The image of an open immersion, as an open subset of the target. -/
def immImage : Opens (X : TopCat) :=
  ⟨Set.range i.hom.base, H.base_open.isOpen_range⟩

/-- The functor $W \mapsto i(W)$ on open subsets, for an open immersion $i : Z \to X$.  It is an
abbreviation, so that the instances for the functor of Mathlib apply. -/
abbrev immOpensFunctor : Opens (Z : TopCat) ⥤ Opens (X : TopCat) :=
  SheafedSpace.IsOpenImmersion.opensFunctor i

/-- The functor $W \mapsto i(W)$ is continuous. -/
instance immOpensFunctor_isContinuous : (immOpensFunctor i).IsContinuous
    (Opens.grothendieckTopology (Z : TopCat)) (Opens.grothendieckTopology (X : TopCat)) :=
  H.base_open.functor_isContinuous

/-- The functor $W \mapsto i(W)$ is left adjoint to $V \mapsto i^{-1}(V)$.  It is an abbreviation,
as `immOpensFunctor` is. -/
abbrev immOpensAdjunction : immOpensFunctor i ⊣ opensMap i :=
  H.base_open.isOpenMap.adjunction

/-- The isomorphism $\mathcal O_Z(W) \cong \mathcal O_X(i(W))$, as a morphism of presheaves. -/
def invAppNatTrans : Z.presheaf ⟶ (immOpensFunctor i).op ⋙ X.presheaf where
  app W := SheafedSpace.IsOpenImmersion.invApp i W.unop
  naturality _ _ ι := SheafedSpace.IsOpenImmersion.inv_naturality i ι

/-- The morphism $\mathcal O_Z(W) \to \mathcal O_X(i(W))$, as a morphism of sheaves of rings. -/
def immStructureSheafHom : structureSheafRing Z ⟶
    ((immOpensFunctor i).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology (Z : TopCat))
      (Opens.grothendieckTopology (X : TopCat))).obj (structureSheafRing X) :=
  ObjectProperty.homMk (Functor.whiskerRight (invAppNatTrans i) (forget₂ CommRingCat RingCat))

/-- The restriction of modules along an open immersion $i : Z \to X$: the sections over $W$ are the
sections over $i(W)$. -/
def immRestrict :
    SheafOfModules.{u} (structureSheafRing X) ⥤ SheafOfModules.{u} (structureSheafRing Z) :=
  SheafOfModules.pushforward (immStructureSheafHom i)

/-- The restriction $\mathcal O_X(V) \to \mathcal O_X(i(i^{-1}(V)))$ is $i^\sharp$ followed by
`immStructureSheafHom i`. -/
theorem immCounitCondition :
    Functor.whiskerRight (NatTrans.op (immOpensAdjunction i).counit) (structureSheafRing X).obj =
      (structureSheafHom i).hom ≫
        (opensMap i).op.whiskerLeft (immStructureSheafHom i).hom := by
  refine NatTrans.ext (funext fun V ↦ ?_)
  change (forget₂ CommRingCat.{u} RingCat.{u}).map
      (X.presheaf.map ((immOpensAdjunction i).counit.app V.unop).op) = _
  rw [show ((immOpensAdjunction i).counit.app V.unop).op =
    (homOfLE (Set.image_preimage_subset i.hom.base V.unop.1)).op from
      congrArg Quiver.Hom.op (Subsingleton.elim _ _),
    ← SheafedSpace.IsOpenImmersion.app_invApp i V.unop, Functor.map_comp]
  rfl

/-- The map `immStructureSheafHom i` followed by $i^\sharp$ and the restriction from $i^{-1}(i(W))$
to $W$ is the identity of $\mathcal O_Z$. -/
theorem immUnitCondition :
    (immStructureSheafHom i).hom ≫
        (immOpensFunctor i).op.whiskerLeft (structureSheafHom i).hom ≫
      Functor.whiskerRight (NatTrans.op (immOpensAdjunction i).unit) (structureSheafRing Z).obj =
        𝟙 (structureSheafRing Z).obj := by
  refine NatTrans.ext (funext fun W ↦ ?_)
  change (forget₂ CommRingCat.{u} RingCat.{u}).map
        (SheafedSpace.IsOpenImmersion.invApp i W.unop) ≫
      (forget₂ CommRingCat.{u} RingCat.{u}).map
        (i.hom.c.app (op ((immOpensFunctor i).obj W.unop))) ≫
      (forget₂ CommRingCat.{u} RingCat.{u}).map
        (Z.presheaf.map ((immOpensAdjunction i).unit.app W.unop).op) = _
  rw [← Functor.map_comp, ← Functor.map_comp, ← Category.assoc,
    SheafedSpace.IsOpenImmersion.invApp_app, ← Functor.map_comp]
  exact (congrArg (forget₂ CommRingCat.{u} RingCat.{u}).map
    ((congrArg Z.presheaf.map (Subsingleton.elim _ (𝟙 (op W.unop)))).trans
      (Z.presheaf.map_id _))).trans ((forget₂ CommRingCat.{u} RingCat.{u}).map_id _)

/-- The restriction along an open immersion $i$ is left adjoint to $i_*$. -/
def immRestrictAdjunction : immRestrict i ⊣ modulePushforward i :=
  SheafOfModules.pushforwardPushforwardAdj (immOpensAdjunction i) (immStructureSheafHom i)
    (structureSheafHom i) (immCounitCondition i) (immUnitCondition i)

/-- The restriction along an open immersion $i$ is $i^*$. -/
def immRestrictIsoPullback : immRestrict i ≅ modulePullback i :=
  (immRestrictAdjunction i).leftAdjointUniq (modulePullbackPushforwardAdjunction i)

/-- The restriction along an open immersion is a right adjoint. -/
instance immRestrict_isRightAdjoint : (immRestrict i).IsRightAdjoint :=
  have : (PresheafOfModules.pushforward (immStructureSheafHom i).hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  SheafOfModules.instIsRightAdjointPushforward (immStructureSheafHom i)

/-- The restriction along an open immersion preserves finite colimits. -/
instance immRestrict_preservesFiniteColimits : PreservesFiniteColimits (immRestrict i) :=
  have : (immRestrict i).IsLeftAdjoint := ⟨_, ⟨immRestrictAdjunction i⟩⟩
  inferInstance

/-- For an open immersion $i$, $i^*$ preserves finite limits. -/
instance modulePullback_preservesFiniteLimits_of_isOpenImmersion :
    PreservesFiniteLimits (modulePullback i) :=
  preservesFiniteLimits_of_natIso (immRestrictIsoPullback i)

end DCAG.Cohomology.RelativeMayerVietoris

end
