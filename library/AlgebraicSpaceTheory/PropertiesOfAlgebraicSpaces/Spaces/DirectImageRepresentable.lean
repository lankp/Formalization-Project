/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DirectImageChartProjectionRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageAlgebraChartSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageRestrictionComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSchemeStructureSharp
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.Topology.Sheaves.Sheafify
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedSites
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.ModulesOnSites.RingedToposSmallModel
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoiRing
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.EtaleCohomology.RecoveringMorphisms.RingedSiteHom
public import SchemeTheory.TopologiesOnSchemes.BigSites.ZariskiPrecoverage
public import SchemeTheory.TopologiesOnSchemes.SiteStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.Smooth.StandardRefinement
public import SchemeTheory.TopologiesOnSchemes.Support.SyntomicSiteRepresentatives
public import SchemeTheory.TopologiesOnSchemes.SyntomicTopology.Coverings
public import SchemeTheory.TopologiesOnSchemes.Zariski.StandardCovering

/-!
# Sections of a direct image along a representable morphism

Let $f \colon X \to Y$ be a representable morphism of algebraic spaces and $V$ an étale chart of
$Y$. Then $X \times_Y V$ is an étale chart of $X$, and the isomorphism $(f_*F)(V) \cong F(X \times_Y
V)$ is the restriction to this chart.

## Main results

* `AlgebraicGeometry.Space.directImageChartProjection_smallEtaleRingedToposHom_representable`: this
  description of the isomorphism.
* `AlgebraicGeometry.Space.fSharp_app_comp_pushforwardAlgebraSectionsIso`: the structure map
  $\mathcal O(V) \to (f_*\mathcal O_X)(V) \cong \Gamma(X \times_Y V)$ is the pullback of functions.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.ToposPullback

universe u u₁ u₂ u₃ v₁ v₂ v₃

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

/-- Let the composition with $L$ be fully faithful, and let an isomorphism $F \cong G$ come from $e
\colon FL \cong GL$. Its component at $LZ$ is the component of $e$ at $Z$. -/
private lemma whiskeringLeft_preimageIso_hom_app {A : Type u₁} [Category.{v₁} A]
    {Bb : Type u₂} [Category.{v₂} Bb] {E : Type u₃} [Category.{v₃} E] (L : A ⥤ Bb)
    [Functor.Full ((Functor.whiskeringLeft A Bb E).obj L)]
    [Functor.Faithful ((Functor.whiskeringLeft A Bb E).obj L)]
    {F G : Bb ⥤ E} (e : L ⋙ F ≅ L ⋙ G) (Z : A) :
    (((Functor.whiskeringLeft A Bb E).obj L).preimageIso e).hom.app (L.obj Z) = e.hom.app Z := by
  rw [Functor.preimageIso_hom]
  exact congrArg (fun t : L ⋙ F ⟶ L ⋙ G ↦ t.app Z)
    (Functor.map_preimage ((Functor.whiskeringLeft A Bb E).obj L) e.hom)

/-- For a sheaf $H$ on the spaces-étale site, the comparison of the direct images on sections over
$V$ is the restriction along the isomorphism of the two descriptions of $X \times_Y V$. -/
theorem smallBaseChange_pushforward_comparisonTypeU_inv_app_apply (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom)
    (H : Sheaf (SpacesEtale.topology B S hS X) (Type u)) (V : SmallEtale B S hS Y.1)
    (a : ((comparisonFunctor B S hS Y ⋙ (spacesBaseChange B S hS f).functor).op ⋙ H.obj).obj
      (op V)) :
    letI := isContinuous_smallBaseChange B S hS f hf
    ((smallBaseChangePushforwardIsoTypeU B S hS f hf).inv.app H).hom.app (op V) a =
      H.obj.map (smallBaseChangeComparisonIso B S hS f hf V).hom.op a :=
  rfl

/-- The isomorphism $(f_*F)(V) \cong F(X \times_Y V)$ is the restriction to the chart $X \times_Y
V$, for a sheaf $F$ which comes from the spaces-étale site. -/
private theorem representable_hom_app_restriction (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom)
    (H : Sheaf (SpacesEtale.topology B S hS X) (Type u)) (V : SmallEtale B S hS Y.1)
    (a : ((smallEtaleDirectImage B S hS f ⋙
      Sheaf.sectionsFunctor (SmallEtale.topology B S hS Y.1) (op V)).obj
      ((smallEtaleComparisonRestriction B S hS X).obj H))) :
    letI := isContinuous_smallBaseChange B S hS f hf
    ((smallEtaleRingedToposHomRepresentableIso B S hS f hf).hom.app
        ((smallEtaleComparisonRestriction B S hS X).obj H)).hom.app (op V) a =
      (directImageChartProjection B S hS f V (chartBaseChangeArrow B S hS f hf V)).app
        ((smallEtaleComparisonRestriction B S hS X).obj H) a := by
  let := isContinuous_smallBaseChange B S hS f hf
  have h0 : ((smallEtaleRingedToposHomRepresentableIso B S hS f hf).hom.app
        ((smallEtaleComparisonRestriction B S hS X).obj H)) =
      (smallToposMorphismTypeUComparison B S hS f ≪≫
        (smallBaseChangePushforwardIsoTypeU B S hS f hf).symm).hom.app H :=
    whiskeringLeft_preimageIso_hom_app _ _ H
  rw [directImageChartProjection_comparison B S hS f V (chartBaseChangeArrow B S hS f hf V) H a,
    h0]
  exact (smallBaseChange_pushforward_comparisonTypeU_inv_app_apply B S hS f hf H V _).symm

/-- For $f$ representable, the isomorphism $(f_*F)(V) \cong F(X \times_Y V)$ is the restriction to
the chart $X \times_Y V$. -/
theorem directImageChartProjection_smallEtaleRingedToposHom_representable (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom)
    (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) (V : SmallEtale B S hS Y.1)
    (a : ((smallEtaleDirectImage B S hS f ⋙
      Sheaf.sectionsFunctor (SmallEtale.topology B S hS Y.1) (op V)).obj F)) :
    letI := isContinuous_smallBaseChange B S hS f hf
    ((smallEtaleRingedToposHomRepresentableIso B S hS f hf).hom.app F).hom.app (op V) a =
      (directImageChartProjection B S hS f V (chartBaseChangeArrow B S hS f hf V)).app F a := by
  let := isContinuous_smallBaseChange B S hS f hf
  set H := (smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj F
  set e : F ≅ (smallEtaleComparisonRestriction B S hS X).obj H :=
    ((smallEtaleComparisonRestriction B S hS X).asEquivalence.counitIso.app F).symm
  refine Function.LeftInverse.injective
    (f := e.hom.hom.app (chartBaseChangeArrow B S hS f hf V).right)
    (g := e.inv.hom.app (chartBaseChangeArrow B S hS f hf V).right)
    (fun x ↦ Sheaf.iso_inv_hom_app_apply e (chartBaseChangeArrow B S hS f hf V).right x) ?_
  rw [← directImageChartProjection_map B S hS f V (chartBaseChangeArrow B S hS f hf V) e.hom a,
    ← representable_hom_app_restriction B S hS f hf H V _]
  exact (Sheaf.hom_congr_app_apply
    ((smallEtaleRingedToposHomRepresentableIso B S hS f hf).hom.naturality e.hom) (op V) a).symm

/-- For $f$ representable, the isomorphism of $f_*\mathcal O_X$ with the direct image along the base
change of charts is given by the restrictions, as sheaves of rings. -/
theorem sheafCompose_smallEtaleRingedToposHom_representableRing (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    letI := isContinuous_smallBaseChange B S hS f hf
    (sheafCompose (SmallEtale.topology B S hS Y.1)
          (forget₂ CommRingCat.{u} RingCat.{u})).map
        ((smallEtaleRingedToposHomRepresentableRingIso B S hS f hf).hom.app
          (smallEtaleRingedTopos B S hS X).O) =
      chartProjectionSharpDirectImage B S hS f hf := by
  let := isContinuous_smallBaseChange B S hS f hf
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext Z
  refine RingCat.hom_ext (RingHom.ext fun z ↦ ?_)
  exact (Sheaf.hom_congr_app_apply
    (smallEtaleRingedToposHom_representableRing_forget B S hS f hf
      (smallEtaleRingedTopos B S hS X).O) Z z).trans
    (directImageChartProjection_smallEtaleRingedToposHom_representable B S hS f hf
      (structureSetSheaf B S hS X) Z.unop z)

/-- For $f$ representable, the structure map of $f$ followed by the isomorphism of $f_*\mathcal O_X$
with the direct image along the base change of charts is the pullback of functions along the
projections ([Stacks, Tag 03G8] (2)). -/
theorem fSharp_comp_smallEtaleRingedToposHom_representableRing (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    letI := isContinuous_smallBaseChange B S hS f hf
    (smallEtaleRingedToposHom B S hS f).fSharp ≫
        (smallEtaleRingedToposHomRepresentableRingIso B S hS f hf).hom.app
          (smallEtaleRingedTopos B S hS X).O =
      cartesianProjectionSharpCommRing B S hS f hf := by
  let := isContinuous_smallBaseChange B S hS f hf
  have := (fullyFaithfulForgetCommRingSheaf.{u, u, u + 1}
    (SmallEtale.topology B S hS Y.1)).faithful
  apply Functor.map_injective (sheafCompose (SmallEtale.topology B S hS Y.1)
    (forget₂ CommRingCat.{u} RingCat.{u}))
  rw [Functor.map_comp, sheafCompose_smallEtaleRingedToposHom_representableRing,
    forgetCommRingSheaf_map_fSharp, sheafCompose_cartesianProjectionSharpCommRing]
  exact structureSharp_comp_chartProjectionSharpDirectImage B S hS f hf

/-- For $f \colon Y \to X$ representable and an étale chart $V$ of $X$, the composite $\mathcal O(V)
\to (f_*\mathcal O_Y)(V) \cong \Gamma(Y \times_X V)$ is the pullback of functions. -/
theorem fSharp_app_comp_pushforwardAlgebraSectionsIso {Xx : AlgebraicSpaces B S hS}
    (Yy : Over Xx) (hY : yoneda.relativelyRepresentable Yy.hom.hom)
    (V : SmallEtale B S hS Xx.1) :
    (smallEtaleRingedToposHom B S hS Yy.hom).fSharp.hom.app (op V) ≫
        (pushforwardAlgebraSectionsIso B S hS Yy hY V).hom =
      ((BigFppfOver.toScheme B S hS).map (hY.snd V.1.hom)).appTop := by
  let := isContinuous_smallBaseChange B S hS Yy.hom hY
  exact NatTrans.congr_app
    (congrArg (fun m : (smallEtaleRingedTopos B S hS Xx).O ⟶
        ((smallBaseChange B S hS Yy.hom hY).sheafPushforwardContinuous CommRingCat.{u}
          (SmallEtale.topology B S hS Xx.1)
          (SmallEtale.topology B S hS Yy.left.1)).obj
        (smallEtaleRingedTopos B S hS Yy.left).O ↦ m.hom)
      (fSharp_comp_smallEtaleRingedToposHom_representableRing B S hS Yy.hom hY)) (op V)

end AlgebraicGeometry.Space
