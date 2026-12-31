/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FpqcTargetLocalityTransfer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FiniteCoproduct
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.SchemeCoverings
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcCoveringRefinement
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.CohenMacaulay.Representable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImageSiteOpen
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat.AtAPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenComplement
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Syntomic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Glueing.SheafCoproduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.Fpqc.SheafConditionAffine
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringBaseChange
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringComposition
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.Zariski
public import Preliminaries.Categories.MorphismProperty.BaseChangeCommSquare
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.ModulesOnSites.IdealSubsheaf
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.SitesAndSheaves.UliftYonedaCoproduct
public import Preliminaries.Topology.Constructible.MeetConstructible
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Descent.EtaleLocal.Fiber
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import SchemeTheory.Descent.LocalOnTarget.Unramified
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.IdealEquality
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import SchemeTheory.Divisors.SequenceSpreadingOut
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnFlatness.Morphisms.FlatMorphisms.EtaleBase
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.Schemes.IdealSheafAffine
public import SchemeTheory.Schemes.ModuleSpecGammaAdditive

/-!
# Properties of morphisms of algebraic spaces that are fpqc local on the base

Let `P` be a property of morphisms of schemes that is étale local on the source and target. It
defines a property of morphisms of algebraic spaces over `S`, namely to have `P` on every étale
chart.

## Main results

* `AlgebraicGeometry.Space.holdsOnEveryEtaleChart_isLocalAtTarget_fpqc`: if `P` is stable under
  base change and local on the base for the fpqc topology of schemes, then the property of
  morphisms of algebraic spaces is fpqc local on the base.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

/-- Let `Q` be a property of morphisms that respects isomorphisms. The second projection of a chosen
fibre product has `Q` if and only if that of any other one has it. -/
theorem CategoryTheory.MorphismProperty.pullback_snd_iff_of_isPullback {C : Type*} [Category* C]
    (Q : MorphismProperty C) [Q.RespectsIso] {W X Y Z : C} {fst : W ⟶ X} {snd : W ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} [HasPullback f g] (sq : IsPullback fst snd f g) : Q (pullback.snd f g) ↔ Q snd := by
  rw [← sq.isoPullback_hom_snd]
  exact (Q.cancel_left_of_respectsIso _ _).symm

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (P : MorphismProperty Scheme.{u})

/-- Let `f : X ⟶ V` be a morphism from an algebraic space to a scheme, `p : U ⟶ X` an étale chart
and `h = p ≫ f`. If the base change of `f` along `k : V' ⟶ V` has `P` on every étale chart, then
the base change of `h` along `k` has `P`. -/
private theorem prop_pullbackSnd_of_chart {X : AlgebraicSpaces B S hS}
    {U V V' : BigFppfOver B S hS} (f : X ⟶ schemeSpace V) (p : yoneda.obj U ⟶ X.obj)
    (hpEtale : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf p)
    (h : U ⟶ V) (hh : yoneda.map h = p ≫ f.hom) (k : V' ⟶ V)
    [P.IsStableUnderBaseChange]
    (hf : HoldsOnEveryEtaleChart B S hS P (pullback.snd f (schemeSpaceMap k)).hom) :
    P (pullback.snd ((BigFppfOver.toScheme B S hS).map h)
      ((BigFppfOver.toScheme B S hS).map k)) := by
  let E : MorphismProperty (BigFppfOver B S hS) :=
    MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)
  have : E.presheaf.IsStableUnderBaseChange := MorphismProperty.relative_isStableUnderBaseChange E
  have sqh := AlgebraicSpaces.isPullback_hom B S hS
    (IsPullback.of_hasPullback f (schemeSpaceMap k))
  have sqW := (IsPullback.of_hasPullback h k).map yoneda
  rw [hh] at sqW
  let pp : yoneda.obj (pullback h k) ⟶ (pullback f (schemeSpaceMap k)).obj :=
    sqh.lift (yoneda.map (pullback.fst h k) ≫ p) (yoneda.map (pullback.snd h k))
      ((Category.assoc _ _ _).trans sqW.w)
  have pp_fst : pp ≫ (pullback.fst f (schemeSpaceMap k)).hom = yoneda.map (pullback.fst h k) ≫ p :=
    sqh.lift_fst _ _ _
  have pp_snd : pp ≫ (pullback.snd f (schemeSpaceMap k)).hom = yoneda.map (pullback.snd h k) :=
    sqh.lift_snd _ _ _
  have outer : IsPullback (pp ≫ (pullback.snd f (schemeSpaceMap k)).hom)
      (yoneda.map (pullback.fst h k)) (schemeSpaceMap k).hom (p ≫ f.hom) := by
    rw [pp_snd]
    exact sqW.flip
  have hpp : E.presheaf pp :=
    MorphismProperty.of_isPullback (P := E.presheaf) (outer.of_right pp_fst sqh.flip).flip hpEtale
  exact (P.pullback_snd_iff_of_isPullback
    ((IsPullback.of_hasPullback h k).map (BigFppfOver.toScheme B S hS))).2
      (hf _ V' pp (𝟙 _) _ hpp (presheaf_etale_id B S hS V')
        ((Category.comp_id _).trans pp_snd.symm))

/-- A morphism from an algebraic space to an affine scheme `T` has `P` on every étale chart if its
base changes to the members of an fpqc covering of `T` by affine schemes do. -/
private theorem holdsOnEveryEtaleChart_of_affineFpqcPresieve
    (hP : IsEtaleLocalOnSourceAndTarget P) [P.IsStableUnderBaseChange]
    [P.IsLocalAtTarget Scheme.fpqcPrecoverage]
    (T : BigAffineFppf B S hS) (R : Presieve T)
    (hR : R.map (BigAffineFppf.toScheme B S hS) ∈
      Scheme.fpqcPrecoverage ((BigAffineFppf.toScheme B S hS).obj T))
    (X : AlgebraicSpaces B S hS)
    (f : X ⟶ schemeSpace ((BigAffineFppf.inclusion B S hS).obj T))
    (hf : ∀ {T' : BigAffineFppf B S hS} (g : T' ⟶ T), R g →
      HoldsOnEveryEtaleChart B S hS P
        (pullback.snd f (schemeSpaceMap ((BigAffineFppf.inclusion B S hS).map g))).hom) :
    HoldsOnEveryEtaleChart B S hS P f.hom := by
  obtain ⟨U, p, hpSurj, hpEtale⟩ := X.property.exists_atlas
  let V := (BigAffineFppf.inclusion B S hS).obj T
  let q := BigFppfOver.toScheme B S hS
  let h : U ⟶ V := yoneda.preimage (p ≫ f.hom)
  have hh : yoneda.map h = p ≫ f.hom := yoneda.map_preimage _
  have hscheme : P (q.map h) := by
    refine (inferInstance : P.IsLocalAtTarget Scheme.fpqcPrecoverage).of_forall_pullbackSnd
      (f := q.map h) hR ?_
    rintro W j _ @⟨T', g, hg⟩
    exact prop_pullbackSnd_of_chart B S hS P f p hpEtale h hh
      ((BigAffineFppf.inclusion B S hS).map g) (hf g hg)
  exact (holdsOnEveryEtaleChart_iff_surjectiveChart B S hS P hP X.property
    (schemeSpace V).property f.hom).mpr ⟨U, V, p, 𝟙 _, h, hpEtale,
      presheaf_etale_id B S hS V, hpSurj, (Category.comp_id (yoneda.map h)).trans hh, hscheme⟩

/-- Let `P` be local on the base for the fpqc topology of schemes. A morphism `f : X ⟶ Y` of
algebraic spaces has `P` on every étale chart if its base changes to the affine schemes over `Y` do.
-/
private theorem holdsOnEveryEtaleChart_of_affine_baseChanges
    [P.IsStableUnderBaseChange] [P.IsLocalAtTarget Scheme.fpqcPrecoverage]
    (hP : IsEtaleLocalOnSourceAndTarget P) {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : ∀ (T : BigAffineFppf B S hS)
      (g : schemeSpace ((BigAffineFppf.inclusion B S hS).obj T) ⟶ Y),
      HoldsOnEveryEtaleChart B S hS P (pullback.snd f g).hom) :
    HoldsOnEveryEtaleChart B S hS P f.hom := by
  intro U V a b h ha hb comm
  let g : schemeSpace V ⟶ Y := ObjectProperty.homMk b
  have sq := AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f g)
  let p : yoneda.obj U ⟶ (pullback f g).obj := sq.lift a (yoneda.map h) comm.symm
  have hp : IsEtale B S hS p :=
    isEtale_of_isEtale_over B S hS (isAlgebraicSpace_yoneda B S hS U) (pullback f g).property
      X.property p a (pullback.fst f g).hom ((isEtale_iff_presheaf_of_yoneda B S hS a).2 ha)
      (isEtale_of_isPullback B S hS _ _ _ _ (IsPullback.of_hasPullback f g).flip
        ((isEtale_iff_presheaf_of_yoneda B S hS b).2 hb)) (sq.lift_fst _ _ _)
  obtain ⟨W, j, hW, hj⟩ := BigFppfOver.exists_affine_zariskiCover V
  let Q : MorphismProperty (AlgebraicSpaces B S hS) :=
    fun _ _ k ↦ HoldsOnEveryEtaleChart B S hS P k.hom
  have : Q.IsStableUnderBaseChange := holdsOnEveryEtaleChart_isStableUnderBaseChange B S hS P hP
  refine MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd (P := P)
    (Scheme.zariskiPrecoverage_le_fpqcPrecoverage _ hj) ?_
  rintro _ _ _ ⟨i⟩
  exact prop_pullbackSnd_of_chart B S hS P (pullback.snd f g) p
    ((isEtale_iff_presheaf_of_yoneda B S hS p).1 hp) h (sq.lift_snd _ _ _).symm (j i)
    (MorphismProperty.pullbackSnd_of_comm Q f (schemeSpaceMap (j i) ≫ g) g (𝟙 _)
      (schemeSpaceMap (j i)) (Category.id_comp _) (hf ⟨W i, hW i⟩ (schemeSpaceMap (j i) ≫ g)))

/-- Let `P` be a property of morphisms of schemes that is étale local on the source and target,
stable under base change, and local on the base for the fpqc topology of schemes. Then having `P` on
every étale chart is local on the base for the fpqc topology on the algebraic spaces over `S`. This
is the fpqc case of [Stacks, Tag 06EN]. -/
theorem holdsOnEveryEtaleChart_isLocalAtTarget_fpqc (hP : IsEtaleLocalOnSourceAndTarget P)
    [P.IsStableUnderBaseChange] [P.IsLocalAtTarget Scheme.fpqcPrecoverage] :
    MorphismProperty.IsLocalAtTarget
      (fun ⦃X Y : AlgebraicSpaces B S hS⦄ (f : X ⟶ Y) ↦ HoldsOnEveryEtaleChart B S hS P f.hom)
      (Topology.precoverage.{u, v} .fpqc B S hS) := by
  let Q : MorphismProperty (AlgebraicSpaces B S hS) :=
    fun _ _ f ↦ HoldsOnEveryEtaleChart B S hS P f.hom
  have : Q.IsStableUnderBaseChange := holdsOnEveryEtaleChart_isStableUnderBaseChange B S hS P hP
  have : Q.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  refine MorphismProperty.IsLocalAtTarget.mk_of_iff (P := Q) ?_
  rintro X Y f _ ⟨I, Yi, gi, rfl, -, -, hfpqc⟩
  refine ⟨fun hf _ g _ _ ↦ Q.pullback_snd f g hf, fun hall ↦
    holdsOnEveryEtaleChart_of_affine_baseChanges B S hS P hP f fun T g ↦ ?_⟩
  obtain ⟨W, -, hW, href⟩ := hfpqc.2 T g.hom
  refine holdsOnEveryEtaleChart_of_affineFpqcPresieve B S hS P hP T W.presieve₀ hW _ _ ?_
  rintro T' k ⟨j⟩
  obtain ⟨i, a, ha⟩ := href j
  let a' : schemeSpace ((BigAffineFppf.inclusion B S hS).obj (W.X j)) ⟶ Yi i :=
    ObjectProperty.homMk a
  have ha' : a' ≫ gi i = schemeSpaceMap ((BigAffineFppf.inclusion B S hS).map (W.f j)) ≫ g :=
    ObjectProperty.hom_ext _ ha
  exact MorphismProperty.pullbackSnd_of_comm Q f (gi i) g a' _ ha' (hall (gi i) (.mk i))

end AlgebraicGeometry.Space

end
