/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DirectImageChartProjectionRepresentableComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DirectImageChartProjection
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SmallEtaleCoveringSieves
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.PseudoCoherentPullbackRepresentable
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforward
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealQuasicoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmallEtaleKernelQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageRestrictionRing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleSectionsInjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureMorphism
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposLowerShriekUnit
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackFree
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackHomAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageComposition
public import Preliminaries.ModulesOnSites.ToposThickening.RestrictScalarsEssentialImage

/-!
# Sections of an iterated direct image along representable morphisms

Let $f \colon X \to Y$ and $g \colon Y \to Z$ be representable morphisms of algebraic spaces and $W$
an étale chart of $Z$. The isomorphisms $((g \circ f)_*F)(W) \cong F(X \times_Z W)$ and
$(g_*f_*F)(W) \cong F(X \times_Y (Y \times_Z W))$ agree.

## Main results

* `AlgebraicGeometry.Space.smallBaseChangeComp_smallEtaleRingedToposHom_representable`: for sheaves
  of sets.
* `AlgebraicGeometry.Space.smallBaseChangeComp_smallEtaleRingedToposHom_compRingIso`: for sheaves of
  rings.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y Z : AlgebraicSpaces B S hS}

/-- The isomorphism $X \times_Z W \cong X \times_Y (Y \times_Z W)$ of étale charts of $X$, over $X
\times_Z W$. -/
def smallBaseChangeCompIndexHom (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : yoneda.relativelyRepresentable f.hom)
    (hg : yoneda.relativelyRepresentable g.hom)
    (hfg : yoneda.relativelyRepresentable (f ≫ g).hom) (W : SmallEtale B S hS Z.1) :
    chartBaseChangeArrow B S hS (f ≫ g) hfg W ⟶
      StructuredArrow.mk ((chartBaseChangeComp B S hS f g W
          (chartBaseChangeArrow B S hS g hg W)).op ≫
        (chartBaseChangeArrow B S hS f hf
          ((smallBaseChange B S hS g hg).obj W)).hom) :=
  StructuredArrow.homMk ((smallBaseChangeComp B S hS f g hf hg hfg).hom.app W).op
    (Quiver.Hom.unop_inj (smallBaseChangeComp_comparison B S hS f g hf hg hfg W))

/-- For a sheaf of sets $F$, the composite $(g_*f_*F)(W) \cong F(X \times_Z W) \cong F(X \times_Y (Y
\times_Z W))$ is the composite of the isomorphisms for $g$ and $f$. -/
theorem smallBaseChangeComp_smallEtaleRingedToposHom_representable (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : yoneda.relativelyRepresentable f.hom)
    (hg : yoneda.relativelyRepresentable g.hom)
    (hfg : yoneda.relativelyRepresentable (f ≫ g).hom)
    (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) (W : SmallEtale B S hS Z.1)
    (α : (smallEtaleDirectImage B S hS g ⋙
      Sheaf.sectionsFunctor (SmallEtale.topology B S hS Z.1) (op W)).obj
      ((smallEtaleDirectImage B S hS f).obj F)) :
    F.obj.map ((smallBaseChangeComp B S hS f g hf hg hfg).hom.app W).op
        (((smallEtaleRingedToposHomRepresentableIso B S hS (f ≫ g) hfg).hom.app F).hom.app
          (op W) (((smallToposMorphismTypeUComp B S hS f g).hom.app F).hom.app (op W) α)) =
      ((smallEtaleRingedToposHomRepresentableIso B S hS f hf).hom.app F).hom.app
          (op ((smallBaseChange B S hS g hg).obj W))
        (((smallEtaleRingedToposHomRepresentableIso B S hS g hg).hom.app
          ((smallEtaleDirectImage B S hS f).obj F)).hom.app (op W) α) :=
  (congrArg (F.obj.map ((smallBaseChangeComp B S hS f g hf hg hfg).hom.app W).op)
      (directImageChartProjection_smallEtaleRingedToposHom_representable B S hS (f ≫ g) hfg F W
        (((smallToposMorphismTypeUComp B S hS f g).hom.app F).hom.app (op W) α))).trans
    ((directImageChartProjection_index_comp B S hS (f ≫ g) W
          (smallBaseChangeCompIndexHom B S hS f g hf hg hfg W) F
          (((smallToposMorphismTypeUComp B S hS f g).hom.app F).hom.app (op W) α)).trans
      ((directImageChartProjection_smallToposMorphismTypeU_comp B S hS f g W
            (chartBaseChangeArrow B S hS g hg W)
            (chartBaseChangeArrow B S hS f hf ((smallBaseChange B S hS g hg).obj W)) F α).trans
        ((directImageChartProjection_smallEtaleRingedToposHom_representable B S hS f hf F
              ((smallBaseChange B S hS g hg).obj W)
              ((directImageChartProjection B S hS g W
                (chartBaseChangeArrow B S hS g hg W)).app
                ((smallEtaleDirectImage B S hS f).obj F) α)).symm.trans
          (congrArg (((smallEtaleRingedToposHomRepresentableIso B S hS f hf).hom.app F).hom.app
              (op ((smallBaseChange B S hS g hg).obj W)))
            (directImageChartProjection_smallEtaleRingedToposHom_representable B S hS g hg
              ((smallEtaleDirectImage B S hS f).obj F) W α).symm))))

/-- The isomorphism $g_*f_*R \cong (g \circ f)_*R$ of sheaves of rings is that of sheaves of sets,
on sections. -/
private theorem compRingIso_hom_app_apply (f : X ⟶ Y) (g : Y ⟶ Z)
    (R : Sheaf (SmallEtale.topology B S hS X.1) CommRingCat.{u}) (W : SmallEtale B S hS Z.1)
    (a : ((pushforwardCommRingFunctor (smallEtaleRingedToposHom B S hS g).toToposHom).obj
      ((pushforwardCommRingFunctor (smallEtaleRingedToposHom B S hS f).toToposHom).obj R)).obj.obj
        (op W)) :
    ((smallEtaleRingedToposHomCompRingIso B S hS f g).hom.app R).hom.app (op W)
        ((pushforwardCommRingCompIso (smallEtaleRingedToposHom B S hS f).toToposHom
          (smallEtaleRingedToposHom B S hS g).toToposHom R).hom.hom.app (op W) a) =
      ((smallToposMorphismTypeUComp B S hS f g).hom.app
        ((smallEtaleRingedTopos B S hS X).forgetRing.obj R)).hom.app (op W) a := by
  have h := pushforwardCommRingCompIso_hom_forget (smallEtaleRingedToposHom B S hS f).toToposHom
    (smallEtaleRingedToposHom B S hS g).toToposHom R
  have h' := underlyingRingSheaf_map_pullbackCommRingSheafFunctorIsoOfNatIso_hom
    (SmallEtale.topology B S hS Z.1) R (smallToposMorphismTypeUComp B S hS f g)
  exact (Sheaf.hom_congr_app_apply h' (op W) _).trans
    (congrArg (((smallToposMorphismTypeUComp B S hS f g).hom.app
      ((smallEtaleRingedTopos B S hS X).forgetRing.obj R)).hom.app (op W))
      (Sheaf.hom_congr_app_apply h (op W) a))

/-- The isomorphism of `smallBaseChangeComp_smallEtaleRingedToposHom_representable` for a sheaf of
rings: the composite $(g_*f_*R)(W) \cong R(X \times_Z W) \cong R(X \times_Y (Y \times_Z W))$ is the
composite of the isomorphisms for $g$ and $f$. -/
theorem smallBaseChangeComp_smallEtaleRingedToposHom_compRingIso (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : yoneda.relativelyRepresentable f.hom)
    (hg : yoneda.relativelyRepresentable g.hom)
    (hfg : yoneda.relativelyRepresentable (f ≫ g).hom)
    (R : Sheaf (SmallEtale.topology B S hS X.1) CommRingCat.{u})
    (W : SmallEtale B S hS Z.1) :
    (pushforwardCommRingCompIso (smallEtaleRingedToposHom B S hS f).toToposHom
            (smallEtaleRingedToposHom B S hS g).toToposHom R).hom.hom.app (op W) ≫
        ((smallEtaleRingedToposHomCompRingIso B S hS f g).hom.app R).hom.app (op W) ≫
        ((smallEtaleRingedToposHomRepresentableRingIso B S hS (f ≫ g) hfg).hom.app R).hom.app
          (op W) ≫
        R.obj.map ((smallBaseChangeComp B S hS f g hf hg hfg).hom.app W).op =
      ((smallEtaleRingedToposHomRepresentableRingIso B S hS g hg).hom.app
            ((pushforwardCommRingFunctor
              (smallEtaleRingedToposHom B S hS f).toToposHom).obj R)).hom.app (op W) ≫
        ((smallEtaleRingedToposHomRepresentableRingIso B S hS f hf).hom.app R).hom.app
          (op ((smallBaseChange B S hS g hg).obj W)) := by
  refine CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_)
  let F := (smallEtaleRingedTopos B S hS X).forgetRing.obj R
  have e₂ := Sheaf.hom_congr_app_apply
    (smallEtaleRingedToposHom_representableRing_forget B S hS (f ≫ g) hfg R) (op W)
    (((smallEtaleRingedToposHomCompRingIso B S hS f g).hom.app R).hom.app (op W)
      ((pushforwardCommRingCompIso (smallEtaleRingedToposHom B S hS f).toToposHom
        (smallEtaleRingedToposHom B S hS g).toToposHom R).hom.hom.app (op W) a))
  have e₃ := Sheaf.hom_congr_app_apply
    (smallEtaleRingedToposHom_representableRing_forget B S hS g hg
    ((pushforwardCommRingFunctor (smallEtaleRingedToposHom B S hS f).toToposHom).obj R)) (op W) a
  have e₄ := Sheaf.hom_congr_app_apply
    (smallEtaleRingedToposHom_representableRing_forget B S hS f hf R)
    (op ((smallBaseChange B S hS g hg).obj W))
    (((smallEtaleRingedToposHomRepresentableRingIso B S hS g hg).hom.app
      ((pushforwardCommRingFunctor
        (smallEtaleRingedToposHom B S hS f).toToposHom).obj R)).hom.app (op W) a)
  refine (congrArg (F.obj.map ((smallBaseChangeComp B S hS f g hf hg hfg).hom.app W).op)
    (e₂.trans (congrArg (((smallEtaleRingedToposHomRepresentableIso B S hS (f ≫ g) hfg).hom.app
      F).hom.app (op W)) (compRingIso_hom_app_apply B S hS f g R W a)))).trans ?_
  exact (smallBaseChangeComp_smallEtaleRingedToposHom_representable B S hS f g hf hg hfg F W
    a).trans (e₄.trans (congrArg
      (((smallEtaleRingedToposHomRepresentableIso B S hS f hf).hom.app F).hom.app
      (op ((smallBaseChange B S hS g hg).obj W))) e₃)).symm

end AlgebraicGeometry.Space
