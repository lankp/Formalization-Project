/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SupportedSectionsPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleSchemeChart
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.Basic

/-!
# Direct image of the sections supported on a closed subset

For a morphism `f : X ⟶ Y` of algebraic spaces over a scheme `S` and a closed subset `T` of
the points of `Y`, the direct image of the subsheaf of an `𝒪_X`-module whose sections are
supported over `|f|⁻¹T` is the subsheaf of the direct image whose sections are supported
on `T`.

## Main results

* `AlgebraicGeometry.Space.pushforward_supportedSectionsSubmodule_range_eq`: the two subsheaves
  of `f_*F` agree chart by chart, as the images of their canonical inclusions.

## References

* [Stacks Project, Tag 085B](https://stacks.math.columbia.edu/tag/085B)
* [Stacks Project, Tag 0859](https://stacks.math.columbia.edu/tag/0859)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The sheaf of sections of an `𝒪_X`-module on the site of the algebraic spaces étale over `X`. -/
private def spacesModuleSections
    (X : AlgebraicSpaces B S hS) :
    Modules.{u, u} B S hS X.1 X.2 ⥤
      Sheaf (SpacesEtale.topology B S hS X) AddCommGrpCat.{u} := by
  letI := comparisonFunctor_isContinuous B S hS X
  let R := (comparisonFunctor B S hS X).sheafPushforwardContinuous AddCommGrpCat.{u}
    (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X)
  letI : R.IsEquivalence := comparisonFunctor_sheafEquivalence B S hS X _
  exact SheafOfModules.toSheaf _ ⋙ R.inv

/-- On étale charts it is the underlying sheaf of the module. -/
private def spacesModuleSectionsIso
    (X : AlgebraicSpaces B S hS) :
    letI := comparisonFunctor_isContinuous B S hS X
    spacesModuleSections B S hS X ⋙
      (comparisonFunctor B S hS X).sheafPushforwardContinuous AddCommGrpCat.{u}
        (SmallEtale.topology B S hS X.1)
        (SpacesEtale.topology B S hS X) ≅ SheafOfModules.toSheaf _ := by
  letI := comparisonFunctor_isContinuous B S hS X
  let R := (comparisonFunctor B S hS X).sheafPushforwardContinuous AddCommGrpCat.{u}
    (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X)
  letI : R.IsEquivalence := comparisonFunctor_sheafEquivalence B S hS X _
  exact Functor.isoWhiskerLeft (SheafOfModules.toSheaf _) R.asEquivalence.counitIso

private theorem spacesModuleSections_map_zero
    (X : AlgebraicSpaces B S hS) (F G : Modules.{u, u} B S hS X.1 X.2) :
    (spacesModuleSections B S hS X).map (0 : F ⟶ G) = 0 := by
  let := comparisonFunctor_isContinuous B S hS X
  let R := (comparisonFunctor B S hS X).sheafPushforwardContinuous AddCommGrpCat.{u}
    (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X)
  let : R.IsEquivalence := comparisonFunctor_sheafEquivalence B S hS X _
  exact (congrArg R.inv.map ((SheafOfModules.toSheaf _).map_zero F G)).trans (R.inv.map_zero _ _)

/-- The zero map of `𝒪_X`-modules induces the zero map on sections over any object of the
spaces-étale site. -/
private theorem spacesModuleSections_map_zero_app
    (X : AlgebraicSpaces B S hS) (G : Modules.{u, u} B S hS X.1 X.2) (A : SpacesEtale B S hS X)
    (x : ((spacesModuleSections B S hS X).obj G).obj.obj (op A)) :
    ((spacesModuleSections B S hS X).map (0 : G ⟶ G)).hom.app (op A) x = 0 := by
  rw [spacesModuleSections_map_zero B S hS X G G]
  simp only [ObjectProperty.zero_hom, zero_app, AddCommGrpCat.hom_zero,
    AddMonoidHom.zero_apply]

/-- The sections of `f_*F` over a chart `W` of `Y` are the sections of `F` over `X ×_Y W`. -/
private def pushforwardSpacesSectionsIso
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    letI := comparisonFunctor_isContinuous B S hS Y
    letI := (spacesBaseChange_isMorphismOfSites B S hS f).isContinuous
    ((smallEtaleRingedToposHom B S hS f).pushforwardModules) ⋙
      Sheaf.moduleSheafFunctor
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)) ≅
    spacesModuleSections B S hS X ⋙
      sheafCompose (SpacesEtale.topology B S hS X) (forget AddCommGrpCat.{u}) ⋙
      (spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type u)
        (SpacesEtale.topology B S hS Y)
        (SpacesEtale.topology B S hS X) ⋙
      (comparisonFunctor B S hS Y).sheafPushforwardContinuous (Type u)
        (SmallEtale.topology B S hS Y.1)
        (SpacesEtale.topology B S hS Y) := by
  letI := comparisonFunctor_isContinuous B S hS X
  letI := comparisonFunctor_isContinuous B S hS Y
  letI := (spacesBaseChange_isMorphismOfSites B S hS f).isContinuous
  exact (smallEtaleRingedToposHom B S hS f).pushforwardModulesUnderlyingIso ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight (spacesModuleSectionsIso B S hS X).symm
      (sheafCompose _ (forget AddCommGrpCat.{u})))
      (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward ≪≫
    Functor.isoWhiskerLeft (spacesModuleSections B S hS X ⋙ sheafCompose _ (forget _))
      (smallEtaleRingedToposHomPushforwardIso B S hS f)

/-- An algebraic space étale over `X` is covered by one étale chart of `X`, which is surjective on
points. -/
private theorem exists_chart_cover
    (X : AlgebraicSpaces B S hS) (U : SpacesEtale B S hS X) :
    ∃ (V : SmallEtale B S hS X.1) (a : (comparisonFunctor B S hS X).obj V ⟶ U),
      Function.Surjective (pointsMap B S hS _ a.hom.left.hom) ∧
      Sieve.generate (Presieve.singleton a) ∈ SpacesEtale.topology B S hS X U := by
  obtain ⟨V, hV⟩ := exists_isSurjective_chart B S hS U.1.left
  let W : SmallEtale B S hS X.1 := ⟨CostructuredArrow.mk (V.1.hom ≫ U.1.hom.hom),
    presheaf_etale_of_isEtale B S hS
      (isEtale_comp B S hS (isEtale_of_presheaf_etale B S hS V.2) U.2)⟩
  let a : (comparisonFunctor B S hS X).obj W ⟶ U :=
    ObjectProperty.homMk (Over.homMk (ObjectProperty.homMk V.1.hom) rfl)
  refine ⟨W, a, hV, ?_⟩
  rw [← PreZeroHypercover.presieve₀_singleton a]
  exact Precoverage.generate_mem_toGrothendieck
    ⟨_, rfl, fun x ↦ (hV x).elim fun y hy ↦ ⟨default, y, hy⟩⟩

private theorem restriction_injective_of_cover
    {C : Type*} [Category C] {J : GrothendieckTopology C}
    (F : Sheaf J AddCommGrpCat.{u}) {U V : C} (a : V ⟶ U)
    (ha : Sieve.generate (Presieve.singleton a) ∈ J U) :
    Function.Injective (F.obj.map a.op) := by
  let F' := (sheafCompose J (forget AddCommGrpCat.{u})).obj F
  exact Presieve.isSeparatedFor_singleton.mp
    ((Presieve.isSheafFor_iff_generate (P := F'.obj) _).mpr
      (F'.property.isSheafFor _ ha)).isSeparatedFor

/-- A section of `G` is in the image of a monomorphism of sheaves if its restriction to a covering
is. -/
private theorem range_of_restriction_mem_range
    {C : Type*} [Category C] {J : GrothendieckTopology C}
    {F G : Sheaf J AddCommGrpCat.{u}} (m : F ⟶ G) (hm : ∀ U, Function.Injective (m.hom.app (op U)))
    {U V W : C} (a : V ⟶ U) (p q : W ⟶ V) (ha : Sieve.generate (Presieve.singleton a) ∈ J U)
    (hpq : IsPullback p q a a) (s : G.obj.obj (op U))
    (hs : G.obj.map a.op s ∈ Set.range (m.hom.app (op V))) :
    s ∈ Set.range (m.hom.app (op U)) := by
  obtain ⟨t, ht⟩ := hs
  have hcompat : F.obj.map p.op t = F.obj.map q.op t := by
    apply hm W
    simp only [← ConcreteCategory.comp_apply, m.hom.naturality]
    change G.obj.map p.op (m.hom.app (op V) t) = G.obj.map q.op (m.hom.app (op V) t)
    rw [ht]
    simpa only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp] using
      congrArg (fun k : W ⟶ U ↦ G.obj.map k.op s) hpq.w
  let F' := (sheafCompose J (forget AddCommGrpCat.{u})).obj F
  have hlim := (Equalizer.Presieve.isSheafFor_singleton_iff
    (F := F'.obj) (f := a) (c := PullbackCone.mk p q hpq.w) hpq.isLimit).mp
      ((Presieve.isSheafFor_iff_generate (P := F'.obj) _).mpr (F'.property.isSheafFor _ ha))
  obtain ⟨t₀, ht₀, -⟩ := (Types.type_equalizer_iff_unique _ _).mp hlim t hcompat
  let t' : (F.obj.obj (op U) : Type u) := t₀
  have ht' : F.obj.map a.op t' = t := ht₀
  refine ⟨t', restriction_injective_of_cover G a ha ?_⟩
  have hnat := ConcreteCategory.congr_hom (m.hom.naturality a.op) t'
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
  rw [← hnat, ht', ht]

/-- The value of `spacesModuleSectionsIso` over one chart. -/
private def spacesSectionsChartIso
    (X : AlgebraicSpaces B S hS) (F : Modules.{u, u} B S hS X.1 X.2) (Q : SmallEtale B S hS X.1) :
    ((spacesModuleSections B S hS X).obj F).obj.obj
        (op ((comparisonFunctor B S hS X).obj Q)) ≅
      F.val.presheaf.obj (op Q) := by
  letI := comparisonFunctor_isContinuous B S hS X
  exact ((evaluation _ AddCommGrpCat).obj (op Q)).mapIso
    ((sheafToPresheaf _ _).mapIso ((spacesModuleSectionsIso B S hS X).app F))

private theorem spacesSectionsChartIso_naturality
    (X : AlgebraicSpaces B S hS) {F G : Modules.{u, u} B S hS X.1 X.2} (m : F ⟶ G)
    (Q : SmallEtale B S hS X.1) (s : ((spacesModuleSections B S hS X).obj F).obj.obj
      (op ((comparisonFunctor B S hS X).obj Q))) :
    (spacesSectionsChartIso B S hS X G Q).hom
      (((spacesModuleSections B S hS X).map m).hom.app
        (op ((comparisonFunctor B S hS X).obj Q)) s) =
      m.val.app (op Q) ((spacesSectionsChartIso B S hS X F Q).hom s) := by
  let := comparisonFunctor_isContinuous B S hS X
  exact (congrArg (fun a ↦ a.hom.app (op Q) s)
    ((spacesModuleSectionsIso B S hS X).hom.naturality m))

private theorem spacesSectionsChartIso_map
    (X : AlgebraicSpaces B S hS) (F : Modules.{u, u} B S hS X.1 X.2)
    {Q Q' : SmallEtale B S hS X.1} (a : Q' ⟶ Q) (s : ((spacesModuleSections B S hS X).obj F).obj.obj
      (op ((comparisonFunctor B S hS X).obj Q))) :
    (spacesSectionsChartIso B S hS X F Q').hom
      (((spacesModuleSections B S hS X).obj F).obj.map
        ((comparisonFunctor B S hS X).map a).op s) =
      F.val.map a.op ((spacesSectionsChartIso B S hS X F Q).hom s) := by
  let := comparisonFunctor_isContinuous B S hS X
  exact ConcreteCategory.congr_hom
    (((spacesModuleSectionsIso B S hS X).hom.app F).hom.naturality a.op) s

private theorem spacesModuleSections_injective
    (X : AlgebraicSpaces B S hS) {F G : Modules.{u, u} B S hS X.1 X.2} (m : F ⟶ G)
    (hm : ∀ Q, Function.Injective (m.val.app (op Q))) (A : SpacesEtale B S hS X) :
    Function.Injective (((spacesModuleSections B S hS X).map m).hom.app (op A)) := by
  obtain ⟨Q, a, -, ha⟩ := exists_chart_cover B S hS X A
  intro s t hst
  apply restriction_injective_of_cover ((spacesModuleSections B S hS X).obj F) a ha
  apply (ConcreteCategory.bijective_of_isIso (spacesSectionsChartIso B S hS X F Q).hom).1
  apply hm Q
  rw [← spacesSectionsChartIso_naturality, ← spacesSectionsChartIso_naturality]
  congr 1
  exact (ConcreteCategory.congr_hom
    (((spacesModuleSections B S hS X).map m).hom.naturality a.op) s).trans
      ((congrArg (fun s ↦ ((spacesModuleSections B S hS X).obj G).obj.map a.op s) hst).trans
        (ConcreteCategory.congr_hom
          (((spacesModuleSections B S hS X).map m).hom.naturality a.op) t).symm)

/-- The points of a chart `Q` of `X` over `X ×_Y W` map to `Y` through `W`. -/
private theorem pointsMap_chart_eq
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) {W : SmallEtale B S hS Y.1}
    {Q : SmallEtale B S hS X.1} (a : (comparisonFunctor B S hS X).obj Q ⟶
      (spacesBaseChange B S hS f).functor.obj ((comparisonFunctor B S hS Y).obj W))
    (x : points B S hS (yoneda.obj Q.1.left)) :
    pointsMap B S hS _ f.hom (pointsMap B S hS _ Q.1.hom x) =
      pointsMap B S hS _ W.1.hom (pointsMap B S hS _
        (a.hom.left ≫ (spacesBaseChange B S hS f).projection.app _).hom x) := by
  have h : ((comparisonFunctor B S hS X).obj Q).1.hom ≫ f =
      (a.hom.left ≫ (spacesBaseChange B S hS f).projection.app _) ≫
        ((comparisonFunctor B S hS Y).obj W).1.hom := by
    rw [Category.assoc, ((spacesBaseChange B S hS f).isPullback _).w, ← Category.assoc, Over.w]
  exact (congrFun (pointsMap_comp B S hS _ Q.1.hom f.hom) x).symm.trans
    ((congrArg (fun k ↦ pointsMap B S hS _ k.hom x) h).trans
      (congrFun (pointsMap_comp B S hS _ _ W.1.hom) x))

/-- Let `i : U ⟶ W` be a morphism of charts of `Y` and `Q` a chart of `X` over `X ×_Y W`.  A point
of `Q` whose image in `W` comes from `U` is in the image of a chart of `X` over `Q` and over
`X ×_Y U`. -/
private theorem exists_chart_lift
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) {W U : SmallEtale B S hS Y.1} (i : U ⟶ W)
    {Q : SmallEtale B S hS X.1} (a : (comparisonFunctor B S hS X).obj Q ⟶
      (spacesBaseChange B S hS f).functor.obj ((comparisonFunctor B S hS Y).obj W))
    (x : points B S hS (yoneda.obj Q.1.left)) (u : points B S hS (yoneda.obj U.1.left))
    (h : pointsMap B S hS _ (yoneda.map i.hom.left) u = pointsMap B S hS _
      (a.hom.left ≫ (spacesBaseChange B S hS f).projection.app _).hom x) :
    ∃ (E : SmallEtale B S hS X.1) (e : E ⟶ Q) (b : (comparisonFunctor B S hS X).obj E ⟶
        (spacesBaseChange B S hS f).functor.obj ((comparisonFunctor B S hS Y).obj U)),
      (comparisonFunctor B S hS X).map e ≫ a =
        b ≫ (spacesBaseChange B S hS f).functor.map ((comparisonFunctor B S hS Y).map i) ∧
      ∃ z, pointsMap B S hS _ (yoneda.map e.hom.left) z = x := by
  let C := spacesBaseChange B S hS f
  let j := (comparisonFunctor B S hS Y).map i
  have h₁ : IsPullback (C.projection.app _) (C.functor.map j).hom.left j.hom.left
      (C.projection.app _) :=
    IsPullback.of_bot (by simpa only [Over.w] using C.isPullback _) (C.projection.naturality j).symm
      (C.isPullback _)
  have h₂ := ((IsPullback.of_hasPullback a (C.functor.map j)).map
    (SpacesEtale.toSpaces B S hS X)).flip.paste_horiz h₁
  obtain ⟨p, -, hp⟩ := exists_point_of_isPullback B S hS h₂ u x h
  obtain ⟨E, g, hg, -⟩ := exists_chart_cover B S hS X (pullback a (C.functor.map j))
  obtain ⟨z, rfl⟩ := hg p
  have := comparisonFunctor_full B S hS X
  obtain ⟨e, he⟩ := (comparisonFunctor B S hS X).map_surjective (g ≫ pullback.fst _ _)
  refine ⟨E, e, g ≫ pullback.snd _ _, ?_, z, ?_⟩
  · rw [he, Category.assoc, pullback.condition, Category.assoc]
  · refine (congrArg (fun k ↦ pointsMap B S hS _ k.hom.left.hom z) he).trans ?_
    exact (congrFun (pointsMap_comp B S hS _ g.hom.left.hom _) z).trans hp

private theorem range_submodule_inclusion
    (X : AlgebraicSpaces B S hS) (M : Modules B S hS X.1 X.2) (N : M.Submodule)
    (U : SmallEtale B S hS X.1) :
    Set.range ((N.ι).val.app (op U)) =
      {s : ↑(M.val.obj (op U)) | s ∈ N.toSubmodule.obj (op U)} := by
  ext s
  constructor
  · rintro ⟨t, rfl⟩
    exact t.2
  · exact fun hs ↦ ⟨⟨s, hs⟩, rfl⟩

private theorem range_supportedSectionsSubmodule
    (X : AlgebraicSpaces B S hS) (T : Set (points B S hS X.1)) (F : Modules B S hS X.1 X.2)
    (W : SmallEtale B S hS X.1) :
    Set.range (((supportedSectionsSubmodule B S hS X.1 X.2 T F).ι).val.app
      (op W)) =
    {s : ↑(F.val.obj (op W)) |
      SectionSupportedIn B S hS X.1 X.2 T F W s} := by
  rw [range_submodule_inclusion B S hS X F _ W]
  ext s
  exact mem_supportedSectionsSubmodule_iff B S hS X.1 X.2 T F W s

/-- A section over an algebraic space étale over `X` is in the subsheaf of the sections supported on
`T` if and only if its restrictions to the étale charts are supported on `T`. -/
private theorem spaces_supported_range_iff
    (X : AlgebraicSpaces B S hS) (T : Set (points B S hS X.1)) (F : Modules.{u, u} B S hS X.1 X.2)
    (A : SpacesEtale B S hS X) (s : ((spacesModuleSections B S hS X).obj F).obj.obj (op A)) :
    s ∈ Set.range (((spacesModuleSections B S hS X).map
      (supportedSectionsSubmodule B S hS X.1 X.2 T F).ι).hom.app (op A)) ↔
    ∀ (Q : SmallEtale B S hS X.1)
      (a : (comparisonFunctor B S hS X).obj Q ⟶ A),
      SectionSupportedIn B S hS X.1 X.2 T F Q
        ((spacesSectionsChartIso B S hS X F Q).hom
          (((spacesModuleSections B S hS X).obj F).obj.map a.op s)) := by
  let N := supportedSectionsSubmodule B S hS X.1 X.2 T F
  let H := spacesModuleSections B S hS X
  have hm (Q) : Function.Injective (N.ι.val.app (op Q)) := Subtype.val_injective
  constructor
  · rintro ⟨t, rfl⟩ Q a
    have hnat := ConcreteCategory.congr_hom ((H.map N.ι).hom.naturality a.op) t
    have hnat' : (H.obj F).obj.map a.op ((H.map N.ι).hom.app (op A) t) =
        (H.map N.ι).hom.app (op ((comparisonFunctor B S hS X).obj Q))
          ((H.obj N.toSheafOfModules).obj.map a.op t) := hnat.symm
    rw [hnat', spacesSectionsChartIso_naturality]
    exact mem_supportedSectionsSubmodule_iff B S hS X.1 X.2 T F Q _ |>.mp
      ((spacesSectionsChartIso B S hS X N.toSheafOfModules Q).hom
        ((H.obj N.toSheafOfModules).obj.map a.op t)).2
  · intro hs
    obtain ⟨Q, a, -, ha⟩ := exists_chart_cover B S hS X A
    obtain ⟨Q', p, q, hpq⟩ := exists_scheme_chart_self_intersection B S hS X a
    apply range_of_restriction_mem_range (H.map N.ι)
      (spacesModuleSections_injective B S hS X N.ι hm) a p q ha hpq
    have ht := hs Q a
    change _ ∈ {s | SectionSupportedIn B S hS X.1 X.2 T F Q s} at ht
    rw [← range_supportedSectionsSubmodule B S hS X T F Q] at ht
    obtain ⟨t, ht⟩ := ht
    refine ⟨(spacesSectionsChartIso B S hS X N.toSheafOfModules Q).inv t, ?_⟩
    apply (ConcreteCategory.bijective_of_isIso (spacesSectionsChartIso B S hS X F Q).hom).1
    rw [spacesSectionsChartIso_naturality]
    have hinv := ConcreteCategory.congr_hom
      (spacesSectionsChartIso B S hS X N.toSheafOfModules Q).inv_hom_id t
    exact (congrArg _ hinv).trans ht

private theorem sectionSupportedIn_iff_restrict_eq_zero
    (X : AlgebraicSpaces B S hS) (T : Set (points B S hS X.1))
    (hT : @IsClosed _ (pointTopology B S hS X.1) T) (F : Modules B S hS X.1 X.2)
    (W : SmallEtale B S hS X.1) (s : F.val.obj (op W)) :
    SectionSupportedIn B S hS X.1 X.2 T F W s ↔
      ∀ (U : SmallEtale B S hS X.1) (i : U ⟶ W),
        ImageInOpen B S hS X.1
          (pointsMap B S hS _ W.1.hom ⁻¹' Tᶜ) i →
        F.val.map i.op s = 0 := by
  classical
  let H := (SheafOfModules.toSheaf _).obj F
  let A := (SmallEtale.toOver B S hS X.1).obj W
  let := pointTopology B S hS X.1
  let := pointTopology B S hS (yoneda.obj A)
  let O : TopologicalSpace.Opens (points B S hS (yoneda.obj A)) :=
    ⟨pointsMap B S hS _ W.1.hom ⁻¹' Tᶜ,
      hT.isOpen_compl.preimage ((pointTopologyFamily B S hS).continuous
        (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS A) X.2 W.1.hom)⟩
  let Z := largestOpenZeroLocus B S hS X.1 H W s
  constructor
  · intro hs U i hi
    apply (largestOpenZeroLocus_restrict_iff B S hS X.1 H W s U i).2
    intro x
    by_contra hx
    exact hi x (hs hx)
  · intro hs x hx
    by_contra hxt
    exact hx (largestOpenZeroLocus_maximal B S hS X.1 H W s O hs hxt)

/-- A section over a chart `W` that is supported on `T` is zero if no point of `W` lies over `T`. -/
private theorem eq_zero_of_sectionSupportedIn
    (X : AlgebraicSpaces B S hS) {T : Set (points B S hS X.1)} {F : Modules B S hS X.1 X.2}
    {W : SmallEtale B S hS X.1} {s : F.val.obj (op W)}
    (hs : SectionSupportedIn B S hS X.1 X.2 T F W s)
    (hW : ∀ x, pointsMap B S hS _ W.1.hom x ∉ T) : s = 0 := by
  have h := (largestOpenZeroLocus_restrict_iff B S hS X.1 (moduleAddSheaf B S hS X.1 X.2 F) W s W
    (𝟙 W)).2 fun x ↦ by_contra fun hx ↦ hW _ (hs hx)
  exact (ConcreteCategory.congr_hom (F.val.presheaf.map_id (op W)) s).symm.trans h

/-- The component of `AlgebraicGeometry.Space.pushforwardSpacesSectionsIso` over an étale chart
`Q` of the target: from sections of the direct image over `Q` to sections of the module over the
inverse image of `Q` on the spaces-étale site. -/
private def pushforwardChartComparison
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (G : Modules.{u, u} B S hS X.1 X.2) (Q : SmallEtale B S hS Y.1) :
    letI := comparisonFunctor_isContinuous B S hS Y
    letI := (spacesBaseChange_isMorphismOfSites B S hS f).isContinuous
    (((smallEtaleRingedToposHom B S hS f).pushforwardModules).obj G).val.obj (op Q) →
      ((spacesModuleSections B S hS X).obj G).obj.obj
        (op ((spacesBaseChange B S hS f).functor.obj
          ((comparisonFunctor B S hS Y).obj Q))) := by
  letI := comparisonFunctor_isContinuous B S hS Y
  letI := (spacesBaseChange_isMorphismOfSites B S hS f).isContinuous
  exact fun s ↦ ((pushforwardSpacesSectionsIso B S hS f).hom.app G).hom.app (op Q) s

/-- The chart comparison is bijective. -/
private theorem pushforwardChartComparison_bijective
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (G : Modules.{u, u} B S hS X.1 X.2) (Q : SmallEtale B S hS Y.1) :
    Function.Bijective (pushforwardChartComparison B S hS f G Q) := by
  let := comparisonFunctor_isContinuous B S hS Y
  let := (spacesBaseChange_isMorphismOfSites B S hS f).isContinuous
  exact (((sheafToPresheaf _ _).mapIso
    ((pushforwardSpacesSectionsIso B S hS f).app G)).app (op Q)).toEquiv.bijective

/-- The chart comparison is natural in the module. -/
private theorem pushforwardChartComparison_naturality
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) {G G' : Modules.{u, u} B S hS X.1 X.2} (m : G ⟶ G')
    (Q : SmallEtale B S hS Y.1)
    (t : (((smallEtaleRingedToposHom B S hS f).pushforwardModules).obj G).val.obj (op Q)) :
    pushforwardChartComparison B S hS f G' Q
        ((((smallEtaleRingedToposHom B S hS f).pushforwardModules).map m).val.app (op Q) t) =
      ((spacesModuleSections B S hS X).map m).hom.app
        (op ((spacesBaseChange B S hS f).functor.obj
          ((comparisonFunctor B S hS Y).obj Q)))
        (pushforwardChartComparison B S hS f G Q t) := by
  let := comparisonFunctor_isContinuous B S hS Y
  let := (spacesBaseChange_isMorphismOfSites B S hS f).isContinuous
  exact congrArg (fun a ↦ a.hom.app (op Q) t)
    ((pushforwardSpacesSectionsIso B S hS f).hom.naturality m)

/-- The chart comparison takes the zero section to the zero section. -/
private theorem pushforwardChartComparison_zero
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (G : Modules.{u, u} B S hS X.1 X.2) (Q : SmallEtale B S hS Y.1) :
    pushforwardChartComparison B S hS f G Q 0 = 0 :=
  have hzero : (((smallEtaleRingedToposHom B S hS f).pushforwardModules).map
      (0 : G ⟶ G)).val.app (op Q) 0 = 0 := map_zero _
  (congrArg (pushforwardChartComparison B S hS f G Q) hzero).symm.trans
    ((pushforwardChartComparison_naturality B S hS f (0 : G ⟶ G) Q 0).trans
      (spacesModuleSections_map_zero_app B S hS X G _ _))

/-- The chart comparison is compatible with restriction along a morphism of étale charts of
the target. -/
private theorem pushforwardChartComparison_restrict
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (G : Modules.{u, u} B S hS X.1 X.2)
    {Q Q' : SmallEtale B S hS Y.1} (i : Q' ⟶ Q)
    (s : (((smallEtaleRingedToposHom B S hS f).pushforwardModules).obj G).val.obj (op Q)) :
    pushforwardChartComparison B S hS f G Q'
        ((((smallEtaleRingedToposHom B S hS f).pushforwardModules).obj G).val.map i.op s) =
      ((spacesModuleSections B S hS X).obj G).obj.map
        ((spacesBaseChange B S hS f).functor.map
          ((comparisonFunctor B S hS Y).map i)).op
        (pushforwardChartComparison B S hS f G Q s) := by
  let := comparisonFunctor_isContinuous B S hS Y
  let := (spacesBaseChange_isMorphismOfSites B S hS f).isContinuous
  exact ConcreteCategory.congr_hom
    (((pushforwardSpacesSectionsIso B S hS f).hom.app G).hom.naturality i.op) s

/-- The chart comparison carries the image of a map of `𝒪_X`-modules to the image of the
induced map on spaces-étale sections: a section of the direct image over `Q` comes from the
direct image of the source exactly when its comparison image comes from the source. -/
private theorem pushforwardChartComparison_mem_range_iff
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) {G G' : Modules.{u, u} B S hS X.1 X.2} (m : G ⟶ G')
    (Q : SmallEtale B S hS Y.1)
    (s : (((smallEtaleRingedToposHom B S hS f).pushforwardModules).obj G').val.obj (op Q)) :
    (∃ t, (((smallEtaleRingedToposHom B S hS f).pushforwardModules).map m).val.app (op Q) t =
        s) ↔
      pushforwardChartComparison B S hS f G' Q s ∈
        Set.range (((spacesModuleSections B S hS X).map m).hom.app
          (op ((spacesBaseChange B S hS f).functor.obj
            ((comparisonFunctor B S hS Y).obj Q)))) := by
  refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ ⟨pushforwardChartComparison B S hS f G Q t,
    (pushforwardChartComparison_naturality B S hS f m Q t).symm⟩, ?_⟩
  rintro ⟨t, ht⟩
  obtain ⟨t', rfl⟩ := (pushforwardChartComparison_bijective B S hS f G Q).2 t
  exact ⟨t', (pushforwardChartComparison_bijective B S hS f G' Q).1
    ((pushforwardChartComparison_naturality B S hS f m Q t').trans ht)⟩

/-- Vanishing of a section of the direct image after restriction to a subchart is detected by
the chart comparison. -/
private theorem pushforwardChartComparison_restrict_eq_zero_iff
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (G : Modules.{u, u} B S hS X.1 X.2)
    {Q Q' : SmallEtale B S hS Y.1} (i : Q' ⟶ Q)
    (s : (((smallEtaleRingedToposHom B S hS f).pushforwardModules).obj G).val.obj (op Q)) :
    ((spacesModuleSections B S hS X).obj G).obj.map
        ((spacesBaseChange B S hS f).functor.map
          ((comparisonFunctor B S hS Y).map i)).op
        (pushforwardChartComparison B S hS f G Q s) = 0 ↔
      (((smallEtaleRingedToposHom B S hS f).pushforwardModules).obj G).val.map i.op s = 0 :=
  ⟨fun h ↦ (pushforwardChartComparison_bijective B S hS f G Q').1
      (((pushforwardChartComparison_restrict B S hS f G i s).trans h).trans
        (pushforwardChartComparison_zero B S hS f G Q').symm),
    fun h ↦ ((pushforwardChartComparison_restrict B S hS f G i s).symm.trans
      (congrArg (pushforwardChartComparison B S hS f G Q') h)).trans
      (pushforwardChartComparison_zero B S hS f G Q')⟩

/-- A section of `f_*F` over a chart `W` of `Y` is supported on the closed subset `T` if and only if
its restrictions to the charts of `X` over `X ×_Y W` are supported on `|f|⁻¹T`. -/
private theorem pushforward_sectionSupportedIn_iff
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (T : Set (points B S hS Y.1))
    (hT : @IsClosed _ (pointTopology B S hS Y.1) T) (F : Modules.{u, u} B S hS X.1 X.2)
    (W : SmallEtale B S hS Y.1)
    (s : (((smallEtaleRingedToposHom B S hS f).pushforwardModules).obj F).val.obj (op W)) :
    SectionSupportedIn B S hS Y.1 Y.2 T
        (((smallEtaleRingedToposHom B S hS f).pushforwardModules).obj F) W s ↔
      ∀ (Q : SmallEtale B S hS X.1) (a : (comparisonFunctor B S hS X).obj Q ⟶ _),
        SectionSupportedIn B S hS X.1 X.2 (pointsMap B S hS X.1 f.hom ⁻¹' T) F Q
          ((spacesSectionsChartIso B S hS X F Q).hom
            (((spacesModuleSections B S hS X).obj F).obj.map a.op
              (pushforwardChartComparison B S hS f F W s))) := by
  let H := (spacesModuleSections B S hS X).obj F
  constructor
  · intro hs Q a x hx
    by_contra hxT
    obtain ⟨U, i, hU, u, hu⟩ := not_not.1 fun h ↦ hxT
      ((pointsMap_chart_eq B S hS f a x).symm ▸ hs h : pointsMap B S hS _ f.hom _ ∈ T)
    obtain ⟨E, e, b, he, z, hz⟩ := exists_chart_lift B S hS f i a x u hu
    refine hx ⟨E, e, (spacesSectionsChartIso_map B S hS X F e _).symm.trans ?_, z, hz⟩
    rw [← ConcreteCategory.comp_apply (H.obj.map a.op), ← H.obj.map_comp, ← op_comp, he, op_comp,
      H.obj.map_comp, ConcreteCategory.comp_apply,
      (pushforwardChartComparison_restrict_eq_zero_iff B S hS f F i s).2 hU, map_zero]
    exact map_zero _
  · refine fun hs ↦ (sectionSupportedIn_iff_restrict_eq_zero B S hS Y T hT _ W s).2 fun U i hi ↦ ?_
    refine (pushforwardChartComparison_restrict_eq_zero_iff B S hS f F i s).1 ?_
    obtain ⟨Q, b, -, hb⟩ := exists_chart_cover B S hS X
      ((spacesBaseChange B S hS f).functor.obj ((comparisonFunctor B S hS Y).obj U))
    apply restriction_injective_of_cover H b hb
    apply (ConcreteCategory.bijective_of_isIso (spacesSectionsChartIso B S hS X F Q).hom).1
    rw [map_zero, map_zero]
    refine eq_zero_of_sectionSupportedIn B S hS X (T := pointsMap B S hS X.1 f.hom ⁻¹' T) ?_
      fun x hx ↦ hi (pointsMap B S hS _ (b.hom.left ≫
        (spacesBaseChange B S hS f).projection.app ((comparisonFunctor B S hS Y).obj U)).hom x) ?_
    · simpa only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using hs Q (b ≫ _)
    · have h := (congrFun (pointsMap_comp B S hS _ (yoneda.map i.hom.left) W.1.hom) _).symm.trans
        (congrArg (fun k ↦ pointsMap B S hS _ k (pointsMap B S hS _ (b.hom.left ≫
          (spacesBaseChange B S hS f).projection.app _).hom x)) (CostructuredArrow.w i.hom))
      exact Set.mem_of_eq_of_mem (h.trans (pointsMap_chart_eq B S hS f b x).symm) hx

/-- For a morphism `f : X ⟶ Y` of algebraic spaces over `S`, a closed subset
`T` of the points of `Y` and an `𝒪_X`-module `F`, the direct image of the subsheaf of sections
supported over `|f|⁻¹T` is the subsheaf of `f_*F` of sections supported on `T`: the two
canonical inclusions into `f_*F` have the same image over every étale chart of `Y`. -/
@[stacks 085B "the identification of the two subsheaves of the direct image"]
theorem pushforward_supportedSectionsSubmodule_range_eq
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (T : Set (points B S hS Y.1))
    (hT : @IsClosed _ (pointTopology B S hS Y.1) T) (F : Modules.{u, u} B S hS X.1 X.2)
    (W : SmallEtale B S hS Y.1) :
    Set.range ((((smallEtaleRingedToposHom B S hS f).pushforwardModules).map
      (supportedSectionsSubmodule B S hS X.1 X.2
        (pointsMap B S hS X.1 f.hom ⁻¹' T) F).ι).val.app (op W)) =
    Set.range (((supportedSectionsSubmodule B S hS Y.1 Y.2 T
      (((smallEtaleRingedToposHom B S hS f).pushforwardModules).obj F)).ι).val.app (op W)) := by
  refine .trans (Set.ext fun s ↦ ?_) (range_supportedSectionsSubmodule B S hS Y T _ W).symm
  exact (pushforwardChartComparison_mem_range_iff B S hS f _ W s).trans
    ((spaces_supported_range_iff B S hS X _ F _ _).trans
      (pushforward_sectionSupportedIn_iff B S hS f T hT F W s).symm)

end AlgebraicGeometry.Space

end
