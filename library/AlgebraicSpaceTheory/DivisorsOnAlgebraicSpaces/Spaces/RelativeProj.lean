/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProj.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactEtaleLocalTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.ConstructionsOfSchemes.BlowUpSeparatedInput.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.Statement
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.Divisors.ReesAlgebra.BlowUp
public import SchemeTheory.Divisors.WeilDivisorClass.RelativeProjFiniteType
public import SchemeTheory.Divisors.WeilDivisorClass.RelativeProjQuasiCompact
public import SchemeTheory.MorphismsOfSchemes.Closure.SchemeTheoreticallyDense
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
import Preliminaries.CommutativeAlgebra.Smooth.Normal
import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
import SchemeTheory.ConstructionsOfSchemes.Blowup.TerminalRelativeProj
import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
import SchemeTheory.TopologiesOnSchemes.Fppf.ContainingSet

/-!
# Graded algebras on an algebraic space and the relative Proj

The relative Proj of a quasi-coherent graded algebra on an algebraic space `X` is presented by its
base change to a surjective étale chart of `X`, or by its base changes to all scheme points of `X`
(Stacks 084B).

## Main definitions

* `AlgebraicGeometry.Space.RelativeProjSituation`: an algebraic space with a quasi-coherent graded
  algebra (Stacks 0849).
* `AlgebraicGeometry.Space.RelativeProjChart`: a relative Proj, presented over a surjective étale
  chart.
* `AlgebraicGeometry.Space.RelativeProjPoints`: a relative Proj, presented over the scheme points.

## Main results

* `AlgebraicGeometry.Space.isSeparated_relativeProj`: the relative Proj is separated.
* `AlgebraicGeometry.Space.isFiniteType_relativeProj`: it is of finite type if the algebra is.
* `AlgebraicGeometry.Space.RelativeProjPoints.pointEquivProjOver`: the points of the relative Proj
  are those of the relative Proj of a scheme.

## References

* [Stacks Project, Tag 0849](https://stacks.math.columbia.edu/tag/0849)
* [Stacks Project, Tag 084B](https://stacks.math.columbia.edu/tag/084B)
* [Stacks Project, Tag 084E](https://stacks.math.columbia.edu/tag/084E)
* [Stacks Project, Tag 084G](https://stacks.math.columbia.edu/tag/084G)
* [Stacks Project, Tag 085D](https://stacks.math.columbia.edu/tag/085D)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u m

/-- **Stacks 0849.**  An algebraic space `X` over a scheme `S`, with a commutative quasi-coherent
graded `𝒪_X`-algebra in nonnegative degrees. -/
@[stacks 0849]
structure RelativeProjSituation where
  /-- The ambient big fppf site. -/
  site : BigFppfSite.{u}
  /-- The base scheme. -/
  base : Scheme.{u}
  /-- The base scheme belongs to the ambient big fppf site. -/
  containsBase : site.Contains base
  /-- The algebraic space over the base. -/
  space : AlgebraicSpaces site base containsBase
  /-- The graded `𝒪_X`-algebra. -/
  algebra : SheafOfModules.GradedAlgebra.{u, m, u, u + 1}
    (structureRingSheaf site base containsBase space)
  /-- Multiplication of homogeneous sections is commutative. -/
  mul_comm (i j : ℤ) (U : (SmallEtale site base containsBase space.1)ᵒᵖ)
      (a : (algebra.piece i).val.obj U) (b : (algebra.piece j).val.obj U) :
    HEq ((algebra.mul i j).app U a b) ((algebra.mul j i).app U b a)
  /-- The homogeneous pieces of negative degree vanish. -/
  negative_isZero (n : ℤ) (hn : n < 0) : Limits.IsZero (algebra.piece n)
  /-- Each homogeneous piece is quasi-coherent. -/
  isQuasicoherent (n : ℤ) : (algebra.piece n).IsQuasicoherentOnSite
  /-- The sections of each piece are fewer than the cutoff of the site,
  so that the relative Proj lies in the site (Stacks 025T, 000H). -/
  sections_hasCardinalLT (n : ℤ) (U : (SmallEtale site base containsBase space.1)ᵒᵖ) :
    HasCardinalLT ↥((algebra.piece n).val.obj U) site.cutoff

attribute [instance] RelativeProjSituation.isQuasicoherent

/-! ### The relative Proj, read on a surjective étale scheme chart -/

section ChartData

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A presentation of `π : P ⟶ X` as a relative Proj over a chart: a surjective étale chart `V ⟶ X`
whose scheme is the base of `t`, and a cartesian square that identifies `P ×_X V` with the relative
Proj of `t`. -/
structure RelativeProjChart {X P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (π : P ⟶ X)
    (t : DCAG.RelativeProj.Situation.{u}) where
  /-- The scheme chart of the target. -/
  chart : BigFppfOver B S hS
  /-- The structure morphism of the chart. -/
  chartHom : yoneda.obj chart ⟶ X
  /-- The chart is étale over the target. -/
  chartHom_etale : (MorphismProperty.inverseImage
    (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)).presheaf chartHom
  /-- The chart is surjective onto the target. -/
  chartHom_surjective : (MorphismProperty.inverseImage
    (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)).presheaf chartHom
  /-- The scheme underlying the chart is the base of the relative Proj situation. -/
  baseIso : (BigFppfOver.toScheme B S hS).obj chart ≅ t.base
  /-- The scheme chart of the source, lying over the chart of the target. -/
  proj : BigFppfOver B S hS
  /-- Its structure morphism to the chart of the target. -/
  projHom : proj ⟶ chart
  /-- The scheme underlying it is the relative Proj of the situation. -/
  projIso : (BigFppfOver.toScheme B S hS).obj proj ≅ t.relativeProj
  /-- Its structure morphism is the structure morphism of the relative Proj. -/
  projHom_comp : (BigFppfOver.toScheme B S hS).map projHom ≫ baseIso.hom =
    projIso.hom ≫ t.relativeProjToBase
  /-- The morphism from the chart of the source to the source. -/
  projToSpace : yoneda.obj proj ⟶ P
  /-- The chart square is cartesian: the chart of the source is `P ×_X V`. -/
  isPullback : IsPullback projToSpace (yoneda.map projHom) π chartHom

end ChartData

namespace RelativeProjChart

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {π : P ⟶ X}
    {t : DCAG.RelativeProj.Situation.{u}} (d : RelativeProjChart B S hS π t)

/-- The morphism from the chart of `P` to the chart of `X` is the structure morphism of the relative
Proj of `t`. -/
theorem map_projHom_eq :
    (BigFppfOver.toScheme B S hS).map d.projHom =
      d.projIso.hom ≫ t.relativeProjToBase ≫ d.baseIso.inv := by
  rw [← Category.assoc, ← d.projHom_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A property of morphisms of schemes that respects isomorphisms and holds for the relative Proj of
`t` holds for the morphism of charts. -/
theorem map_projHom_property (Q : MorphismProperty Scheme.{u}) (hQiso : Q.RespectsIso)
    (hQ : Q t.relativeProjToBase) : Q ((BigFppfOver.toScheme B S hS).map d.projHom) := by
  have := hQiso
  rw [d.map_projHom_eq]
  exact MorphismProperty.RespectsIso.precomp Q d.projIso.hom _
    (MorphismProperty.RespectsIso.postcomp Q d.baseIso.inv _ hQ)

/-- The chart of `P` is étale over `P`. -/
theorem projToSpace_etale : (MorphismProperty.inverseImage
    (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)).presheaf d.projToSpace :=
  (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback d.isPullback.flip
    d.chartHom_etale

/-- The chart of `P` is surjective onto `P`. -/
theorem projToSpace_surjective : (MorphismProperty.inverseImage
    (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)).presheaf d.projToSpace :=
  (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback d.isPullback.flip
    d.chartHom_surjective

include d in
/-- A property of morphisms of schemes that respects isomorphisms and holds for the relative Proj of
`t` holds for `π` on a surjective étale chart (Stacks 03MJ, condition (2)). -/
theorem holdsOnSurjectiveEtaleChart (Q : MorphismProperty Scheme.{u}) (hQiso : Q.RespectsIso)
    (hQ : Q t.relativeProjToBase) : HoldsOnSurjectiveEtaleChart B S hS Q π :=
  ⟨d.proj, d.chart, d.projToSpace, d.chartHom, d.projHom, d.projToSpace_etale,
    d.chartHom_etale, d.projToSpace_surjective, d.isPullback.w.symm,
    d.map_projHom_property Q hQiso hQ⟩

/-- The projection of the base change of `π` along the chart of the target is, up to the
canonical isomorphism, the structure morphism of the chart of the source. -/
private theorem isPullback_pullback_snd :
    IsPullback (d.isPullback.isoIsPullback _ _
      (IsPullback.of_hasPullback π d.chartHom)).inv (pullback.snd π d.chartHom)
      (yoneda.map d.projHom) (𝟙 (yoneda.obj d.chart)) := by
  refine IsPullback.of_horiz_isIso ⟨?_⟩
  rw [Category.comp_id]
  exact IsPullback.isoIsPullback_inv_snd _ _ d.isPullback (IsPullback.of_hasPullback π d.chartHom)

/-- If the relative Proj of `t` is quasi-compact over its base, then so is the base change of `π` to
the chart. -/
theorem isQuasiCompact_pullback_snd (hQ : AlgebraicGeometry.QuasiCompact t.relativeProjToBase) :
    IsQuasiCompact B S hS (pullback.snd π d.chartHom) := by
  have hmap : AlgebraicGeometry.QuasiCompact ((BigFppfOver.toScheme B S hS).map d.projHom) :=
    d.map_projHom_property (@AlgebraicGeometry.QuasiCompact.{u})
      MorphismProperty.IsStableUnderBaseChange.respectsIso hQ
  have hyon : IsQuasiCompact B S hS (yoneda.map d.projHom) :=
    isQuasiCompact_of_presheaf_quasiCompact B S hS
      (presheaf_yoneda_map_of_inverseImage B S hS
        AlgebraicGeometry.quasiCompact_isStableUnderBaseChange d.projHom hmap)
  exact isQuasiCompact_of_isPullback B S hS d.isPullback_pullback_snd hyon

/-- If the relative Proj of `t` is quasi-compact over its base, then `π` is quasi-compact. -/
private theorem isQuasiCompact_of_relativeProjToBase
    (d : RelativeProjChart B S hS π t) (hP : IsAlgebraicSpace B S hS P)
    (hX : IsAlgebraicSpace B S hS X) (hQ : AlgebraicGeometry.QuasiCompact t.relativeProjToBase) :
    IsQuasiCompact B S hS π :=
  isQuasiCompact_of_surjectiveEtale_atlas B S hS π hP hX d.chart d.chartHom
    (isSurjective_of_presheafSurjective B S hS d.chartHom d.chartHom_surjective)
    ((isEtale_iff_presheaf_of_yoneda B S hS d.chartHom).2 d.chartHom_etale)
    (d.isQuasiCompact_pullback_snd hQ)

/-- If the relative Proj of `t` is separated over its base, then so is the base change of `π` to the
chart. -/
theorem isSeparated_pullback_snd
    (hQ : _root_.AlgebraicGeometry.IsSeparated t.relativeProjToBase) :
    IsSeparated B S hS (pullback.snd π d.chartHom) := by
  have hstable : ((MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have hmap : _root_.AlgebraicGeometry.IsSeparated
      ((BigFppfOver.toScheme B S hS).map d.projHom) :=
    d.map_projHom_property (@_root_.AlgebraicGeometry.IsSeparated.{u}) inferInstance hQ
  have hyon : IsSeparated B S hS (yoneda.map d.projHom) :=
    (isSeparated_yoneda_map_iff B S hS d.projHom).2 hmap
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf.diagonal) d.isPullback_pullback_snd hyon

end RelativeProjChart

section Main

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 084E.**  The relative Proj of a graded algebra on `X` is separated over `X`. -/
@[stacks 084E, ega "II 8.14.1" "more general"]
theorem isSeparated_relativeProj {X P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hP : IsAlgebraicSpace B S hS P) (π : P ⟶ X)
    {t : DCAG.RelativeProj.Situation.{u}} (d : RelativeProjChart B S hS π t) :
    IsSeparated B S hS π :=
  isSeparated_of_etaleChart B S hS hP d.chartHom_surjective d.chartHom_etale
    (d.isSeparated_pullback_snd (DCAG.RelativeProj.Situation.isSeparated_relativeProjToBase t))

/-- **Stacks 084G.**  The relative Proj of a graded algebra of finite type on `X` is of finite type
over `X`. -/
@[stacks 084G]
theorem isFiniteType_relativeProj {X P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hP : IsAlgebraicSpace B S hS P) (hX : IsAlgebraicSpace B S hS X) (π : P ⟶ X)
    {t : DCAG.RelativeProj.Situation.{u}} (d : RelativeProjChart B S hS π t)
    (h : t.IsFiniteType) :
    IsFiniteType B S hS π :=
  ⟨isLocallyOfFiniteType_of_holdsOnSurjectiveEtaleChart B S hS
      (d.holdsOnSurjectiveEtaleChart (@AlgebraicGeometry.LocallyOfFiniteType.{u})
        MorphismProperty.IsStableUnderBaseChange.respectsIso
        (DCAG.RelativeProj.Situation.relativeProj_locallyOfFiniteType t h)),
    RelativeProjChart.isQuasiCompact_of_relativeProjToBase d hP hX
      (DCAG.RelativeProj.Situation.relativeProj_quasiCompact t h)⟩

end Main

/-! ### Presentations over the scheme points -/

section DegreeOne

open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj (relativeProj)

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The morphisms `T' ⟶ Z` of the site over `T` are the morphisms of the underlying schemes over the
scheme of `T`. -/
def overEquivSchemeOver {T Z T' : BigFppfOver B S hS} (g : Z ⟶ T) (r : T' ⟶ T) :
    {s : T' ⟶ Z // s ≫ g = r} ≃
      {h : (BigFppfOver.toScheme B S hS).obj T' ⟶ (BigFppfOver.toScheme B S hS).obj Z //
        h ≫ (BigFppfOver.toScheme B S hS).map g = (BigFppfOver.toScheme B S hS).map r} where
  toFun s := ⟨(BigFppfOver.toScheme B S hS).map s.1, by
    rw [← CategoryTheory.Functor.map_comp, s.2]⟩
  invFun h := ⟨Over.homMk (ObjectProperty.homMk h.1) (by
      apply ObjectProperty.hom_ext
      change h.1 ≫ (Over.hom Z).hom = (Over.hom T').hom
      have hwg : (BigFppfOver.toScheme B S hS).map g ≫ (Over.hom T).hom = (Over.hom Z).hom :=
        congrArg (fun m ↦ m.hom) (Over.w g)
      have hwr : (BigFppfOver.toScheme B S hS).map r ≫ (Over.hom T).hom = (Over.hom T').hom :=
        congrArg (fun m ↦ m.hom) (Over.w r)
      rw [← hwg, ← Category.assoc, h.2, hwr]),
    Over.OverMorphism.ext (ObjectProperty.hom_ext _ h.2)⟩
  left_inv s := by
    apply Subtype.ext
    apply Over.OverMorphism.ext
    apply ObjectProperty.hom_ext
    rfl
  right_inv h := Subtype.ext rfl

/-- An isomorphism `Y ≅ Y'` over `T` induces a bijection between the morphisms over `T` to `Y` and
to `Y'`. -/
def overEquivOfIso {C : Type*} [Category C] {W T Y Y' : C} (e : Y ≅ Y') {p : Y ⟶ T}
    {p' : Y' ⟶ T} (h : p = e.hom ≫ p') (k : W ⟶ T) :
    {g : W ⟶ Y // g ≫ p = k} ≃ {g : W ⟶ Y' // g ≫ p' = k} where
  toFun g := ⟨g.1 ≫ e.hom, by rw [Category.assoc, ← h, g.2]⟩
  invFun g := ⟨g.1 ≫ e.inv, by rw [Category.assoc, h, Iso.inv_hom_id_assoc, g.2]⟩
  left_inv g := Subtype.ext (by simp)
  right_inv g := Subtype.ext (by simp)

/-- A presentation of `π : P ⟶ X` as a relative Proj over the scheme points of `X`: for each point
`f : T ⟶ X`, a graded algebra on the scheme of `T`, and a cartesian square that identifies `T ×_X P`
with its relative Proj. -/
structure RelativeProjPoints {X P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (π : P ⟶ X) where
  /-- The restriction of the graded algebra to a scheme point of the base. -/
  algebra (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X) :
    SheafGradedAlgebra ((BigFppfOver.toScheme B S hS).obj T)
  /-- The object of the site representing the base change of `π` along the point. -/
  fibre (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X) : BigFppfOver B S hS
  /-- Its scheme is the relative Proj of the restricted algebra. -/
  fibreIso (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X) :
    (BigFppfOver.toScheme B S hS).obj (fibre T f) ≅ (relativeProj (algebra T f)).scheme
  /-- Its structure morphism to the test object. -/
  fibreHom (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X) : fibre T f ⟶ T
  /-- That structure morphism is the structure morphism of the relative Proj. -/
  fibreHom_comp (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X) :
    (BigFppfOver.toScheme B S hS).map (fibreHom T f) =
      (fibreIso T f).hom ≫ (relativeProj (algebra T f)).toBase
  /-- The morphism from the base change to the source. -/
  fibreToSpace (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X) : yoneda.obj (fibre T f) ⟶ P
  /-- The square is cartesian: the object is `T ×_X P`. -/
  isPullback (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X) :
    IsPullback (fibreToSpace T f) (yoneda.map (fibreHom T f)) π f

namespace RelativeProjPoints

variable {B S hS} {X P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {π : P ⟶ X}
    (d : RelativeProjPoints B S hS π)

/-- The points of `P` over `f ∘ r` are the sections over `r` of `T ×_X P ⟶ T`. -/
noncomputable def pointEquivOver (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X)
    {T' : BigFppfOver B S hS} (r : T' ⟶ T) :
    {u : yoneda.obj T' ⟶ P // u ≫ π = yoneda.map r ≫ f} ≃
      {s : T' ⟶ d.fibre T f // s ≫ d.fibreHom T f = r} where
  toFun u := ⟨Yoneda.fullyFaithful.preimage
      ((d.isPullback T f).lift u.1 (yoneda.map r) u.2), by
    apply Yoneda.fullyFaithful.map_injective
    rw [CategoryTheory.Functor.map_comp, Yoneda.fullyFaithful.map_preimage,
      (d.isPullback T f).lift_snd]⟩
  invFun s := ⟨yoneda.map s.1 ≫ d.fibreToSpace T f, by
    rw [Category.assoc, (d.isPullback T f).w, ← Category.assoc,
      ← CategoryTheory.Functor.map_comp, s.2]⟩
  left_inv u := by
    apply Subtype.ext
    change yoneda.map (Yoneda.fullyFaithful.preimage _) ≫ _ = _
    rw [Yoneda.fullyFaithful.map_preimage, (d.isPullback T f).lift_fst]
  right_inv s := by
    apply Subtype.ext
    apply Yoneda.fullyFaithful.map_injective
    rw [Yoneda.fullyFaithful.map_preimage]
    refine (d.isPullback T f).hom_ext ?_ ?_
    · exact (d.isPullback T f).lift_fst _ _ _
    · rw [(d.isPullback T f).lift_snd, ← CategoryTheory.Functor.map_comp, s.2]

/-- The section that belongs to a point of `P` maps to this point. -/
theorem map_pointEquivOver (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X)
    {T' : BigFppfOver B S hS} (r : T' ⟶ T)
    (u : {u : yoneda.obj T' ⟶ P // u ≫ π = yoneda.map r ≫ f}) :
    yoneda.map (d.pointEquivOver T f r u).1 ≫ d.fibreToSpace T f = u.1 :=
  congrArg Subtype.val ((d.pointEquivOver T f r).left_inv u)

/-- The points of `P` over `f ∘ r` are the morphisms over `T` from the scheme of `T'` to the
relative Proj of the graded algebra on `T`. -/
noncomputable def pointEquivProjOver (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X)
    {T' : BigFppfOver B S hS} (r : T' ⟶ T) :
    {u : yoneda.obj T' ⟶ P // u ≫ π = yoneda.map r ≫ f} ≃
      {g : (BigFppfOver.toScheme B S hS).obj T' ⟶ (relativeProj (d.algebra T f)).scheme //
        g ≫ (relativeProj (d.algebra T f)).toBase = (BigFppfOver.toScheme B S hS).map r} :=
  (d.pointEquivOver T f r).trans <|
    (overEquivSchemeOver B S hS (d.fibreHom T f) r).trans
      (overEquivOfIso (d.fibreIso T f) (d.fibreHom_comp T f) _)

/-- The value of `pointEquivProjOver`. -/
theorem pointEquivProjOver_apply (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X)
    {T' : BigFppfOver B S hS} (r : T' ⟶ T)
    (u : {u : yoneda.obj T' ⟶ P // u ≫ π = yoneda.map r ≫ f}) :
    (d.pointEquivProjOver T f r u).1 =
      (BigFppfOver.toScheme B S hS).map (d.pointEquivOver T f r u).1 ≫ (d.fibreIso T f).hom :=
  rfl

/-- The bijection `pointEquivOver` is natural in the test object. -/
theorem pointEquivOver_natural (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X)
    {T' T'' : BigFppfOver B S hS} (r : T' ⟶ T) (r' : T'' ⟶ T')
    (u : {u : yoneda.obj T' ⟶ P // u ≫ π = yoneda.map r ≫ f}) :
    d.pointEquivOver T f (r' ≫ r) ⟨yoneda.map r' ≫ u.1, by
        rw [Category.assoc, u.2, ← Category.assoc, ← CategoryTheory.Functor.map_comp]⟩
      = ⟨r' ≫ (d.pointEquivOver T f r u).1, by
        rw [Category.assoc, (d.pointEquivOver T f r u).2]⟩ := by
  refine (Equiv.eq_symm_apply _).1 ?_
  apply Subtype.ext
  change yoneda.map r' ≫ u.1 =
    yoneda.map (r' ≫ (d.pointEquivOver T f r u).1) ≫ d.fibreToSpace T f
  rw [CategoryTheory.Functor.map_comp, Category.assoc, map_pointEquivOver]

/-- The bijection `pointEquivProjOver` is natural in the test object. -/
theorem pointEquivProjOver_natural (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X)
    {T' T'' : BigFppfOver B S hS} (r : T' ⟶ T) (r' : T'' ⟶ T')
    (u : {u : yoneda.obj T' ⟶ P // u ≫ π = yoneda.map r ≫ f}) :
    (d.pointEquivProjOver T f (r' ≫ r) ⟨yoneda.map r' ≫ u.1, by
        rw [Category.assoc, u.2, ← Category.assoc, ← CategoryTheory.Functor.map_comp]⟩).1
      = (BigFppfOver.toScheme B S hS).map r' ≫ (d.pointEquivProjOver T f r u).1 := by
  rw [pointEquivProjOver_apply, pointEquivProjOver_apply,
    congrArg Subtype.val (pointEquivOver_natural d T f r r' u)]
  change (BigFppfOver.toScheme B S hS).map (r' ≫ _) ≫ _ = _
  rw [CategoryTheory.Functor.map_comp, Category.assoc]

end RelativeProjPoints

end DegreeOne

end AlgebraicGeometry.Space

end
