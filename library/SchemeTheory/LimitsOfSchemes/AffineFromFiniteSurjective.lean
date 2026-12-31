/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/AffineFromFiniteSurjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import SchemeTheory.CohomologyOfSchemes.FiniteSurjectiveAffine
public import SchemeTheory.CohomologyOfSchemes.IdealPowerSmul.Splitting
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.IntegralSupport
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.CohomologyOfSchemes.StalkBridge.Basic
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Divisors.TorsionQuasicoherent.Basic
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Finite
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Surjective
public import SchemeTheory.LimitsOfSchemes.Descent.Finiteness.FiniteLimitPresentation
public import SchemeTheory.LimitsOfSchemes.EventualFiniteness.Basic
public import SchemeTheory.LimitsOfSchemes.ObjectDescent.Basic
public import SchemeTheory.LimitsOfSchemes.Perfect.Limits
public import SchemeTheory.MoreOnFlatness.SubschemeLimitQcqs
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.FinitePresentationOpenImmersion
public import SchemeTheory.MorphismsOfSchemes.Proper.QuasiSeparated
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic
public import SchemeTheory.PropertiesOfSchemes.IdealPowerAnnihilator

/-!
# Affineness of the target of a finite surjective morphism

A scheme receiving a finite surjective morphism from an affine scheme is affine.

## Main results

* `DCAG.AffineFromFiniteSurjective.exists_isAffine_finitePresentation_of_isFinite_surjective`: a
  finite surjective morphism with affine source may be replaced by one which is in addition of
  finite presentation.
* `DCAG.AffineFromFiniteSurjective.exists_isLimit_isNoetherian`: a quasi-compact and quasi-separated
  scheme is the inverse limit of a directed system of Noetherian schemes with affine transition
  morphisms.
* `DCAG.AffineFromFiniteSurjective.isAffine_of_finite_surjective`: the target of a finite surjective
  morphism of schemes with affine source is affine.

## References

* [Stacks Project, Tag 01ZT](https://stacks.math.columbia.edu/tag/01ZT)
-/

public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace DCAG.AffineFromFiniteSurjective

/-! ### Reduction to a morphism of finite presentation -/

/-- In an inverse system over `S` with closed immersions as transition morphisms and with a limit
which is affine and finite over `S`, some stage is affine and finite over `S`. -/
private theorem exists_isAffine_isFinite_stage {X S : Scheme.{u}} (f : X ⟶ S) [IsFinite f]
    [IsAffine X] [CompactSpace S] [QuasiSeparatedSpace S] {I : Type u} [Preorder I] [Nonempty I]
    [IsDirected I (· ≤ ·)] (D : Iᵒᵖ ⥤ Scheme.{u}) (t : D ⟶ (Functor.const Iᵒᵖ).obj S)
    (p : (Functor.const Iᵒᵖ).obj X ⟶ D) (hlim : IsLimit (Cone.mk X p))
    (hfac : ∀ i, p.app i ≫ t.app i = f) (hfp : ∀ i, FinitePresentation (t.app i))
    [htrans : ∀ {i j : Iᵒᵖ} (g : i ⟶ j), IsClosedImmersion (D.map g)] :
    ∃ i : Iᵒᵖ, IsAffine (D.obj i) ∧ IsFinite (t.app i) := by
  have hcs (i : Iᵒᵖ) := compactSpace_and_quasiSeparatedSpace_of_hom (Y := S) (t.app i) (hfp i).2
  have : ∀ i, CompactSpace (D.obj i) := fun i ↦ (hcs i).1
  have : ∀ i, QuasiSeparatedSpace (D.obj i) := fun i ↦ (hcs i).2
  have : ∀ i, LocallyOfFinitePresentation (t.app i) := fun i ↦ (hfp i).1
  obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.mp
    (eventually_isFinite_of_isLimit_of_isIntegral D t (Cone.mk X p) hlim f
      (fun i ↦ (hfac _).symm) (fun {_ _} h ↦ inferInstance) (fun {_ _} h ↦ inferInstance))
  have : IsAffine (Cone.mk X p).pt := ‹IsAffine X›
  obtain ⟨a, ha⟩ := Scheme.exists_isAffine_of_isLimit D (Cone.mk X p) hlim
  obtain ⟨k, hak, hik⟩ := directed_of (· ≤ ·) a.unop i₀
  exact ⟨.op k, isAffine_of_isAffineHom (D.map (homOfLE hak).op), hi₀ k hik⟩

/-- A finite surjective morphism with affine source onto a quasi-compact and quasi-separated scheme
may be replaced by one which is in addition of finite presentation. -/
theorem exists_isAffine_finitePresentation_of_isFinite_surjective {X S : Scheme.{u}} (f : X ⟶ S)
    [IsFinite f] [Surjective f] [IsAffine X] [CompactSpace S] [QuasiSeparatedSpace S] :
    ∃ (X' : Scheme.{u}) (f' : X' ⟶ S),
      IsAffine X' ∧ IsFinite f' ∧ FinitePresentation f' ∧ Surjective f' := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨I, _, _, _, D, t, p, hlim, hcompat, hstage, htrans, hproj⟩ :=
    exists_isLimit_finitePresentation_closedImmersion f
  have hfac (i : Iᵒᵖ) : p.app i ≫ t.app i = f := by simpa using congr_app hcompat i
  obtain ⟨i, haff, hfin⟩ :=
    exists_isAffine_isFinite_stage f D t p hlim hfac fun i ↦ (hstage i).1
  have : Surjective (p.app i ≫ t.app i) := hfac i ▸ inferInstance
  exact ⟨D.obj i, t.app i, haff, hfin, (hstage i).1, Surjective.of_comp (p.app i) (t.app i)⟩

/-! ### The Noetherian approximation of the base -/

/-- A quasi-compact and quasi-separated scheme is the inverse limit of a directed system of
Noetherian schemes whose transition morphisms are affine. -/
theorem exists_isLimit_isNoetherian (S : Scheme.{u}) [CompactSpace S] [QuasiSeparatedSpace S] :
    ∃ (J : Type u) (_ : Preorder J) (_ : Nonempty J) (_ : IsDirected J (· ≤ ·))
      (A : Jᵒᵖ ⥤ Scheme.{u}) (pS : (Functor.const Jᵒᵖ).obj S ⟶ A)
      (_ : IsLimit (Cone.mk S pS)),
      (∀ {i j : Jᵒᵖ} (g : i ⟶ j), IsAffineHom (A.map g)) ∧ ∀ i, IsNoetherian (A.obj i) := by
  let Q := LimitFPObjectDescent.finiteTypeSchemeApproximation S
  exact ⟨Q.indexType, Q.indexPreorder, Q.indexNonempty, Q.indexDirected, Q.stages, Q.projection,
    Q.limit, Q.transition_affine, fun i ↦ have := Q.stage_locallyOfFiniteType i
      have := Q.stage_quasiCompact i
      isNoetherian_of_locallyOfFiniteType_terminal_from _⟩

/-! ### Affineness of the target -/

/-- A finite surjective morphism of finite presentation to a cofiltered limit of quasi-compact,
quasi-separated schemes with affine transition morphisms is the base change of a finite surjective
morphism to a stage. -/
private theorem exists_isFinite_surjective_model {I : Type u} [Category.{u} I] [IsCofiltered I]
    [Quiver.IsThin I] (A : I ⥤ Scheme.{u}) (c : Cone A) (hc : IsLimit c)
    [∀ {i j : I} (g : i ⟶ j), IsAffineHom (A.map g)] [∀ i, CompactSpace (A.obj i)]
    [∀ i, QuasiSeparatedSpace (A.obj i)] (X : Over c.pt) [IsFinite X.hom] [Surjective X.hom]
    (hX : FinitePresentation X.hom) :
    ∃ (i : I) (Y : Over (A.obj i)), IsFinite Y.hom ∧ Surjective Y.hom ∧
      Nonempty (X ≅ (Over.pullback (c.π.app i)).obj Y) := by
  obtain ⟨j, Y, hY, ⟨e⟩⟩ :=
    LimitFPObjectDescent.exists_model_of_finitePresentation A c hc X hX
  obtain ⟨_, _⟩ := compactSpace_and_quasiSeparatedSpace_of_hom Y.hom hY.2
  let T : Over (A.obj j) := Over.mk (𝟙 (A.obj j))
  have : CompactSpace T.left := inferInstanceAs (CompactSpace (A.obj j))
  have : QuasiSeparatedSpace T.left := inferInstanceAs (QuasiSeparatedSpace (A.obj j))
  let f : Y ⟶ T := Over.homMk Y.hom
  have : LocallyOfFinitePresentation f.left := hY.1
  have : MorphismProperty.RespectsIso @IsFinite :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hlim (P : MorphismProperty Scheme.{u}) [P.RespectsIso] (h : P X.hom) :
      P ((Over.pullback (c.π.app j)).map f).left :=
    (overPullback_map_terminal_iff P _ Y).mpr (prop_of_overIso P e h)
  have : IsFinite ((Over.pullback (c.π.app j)).map f).left := hlim @IsFinite ‹_›
  have : Surjective ((Over.pullback (c.π.app j)).map f).left := hlim @Surjective ‹_›
  obtain ⟨k, g, hfin⟩ := exists_isFinite_baseChange_of_isLimit A c hc j Y T f
  obtain ⟨l, h, hsurj⟩ := exists_surjective_baseChange_of_surjective_limitBaseChange A c hc j Y T f
  let a := IsCofiltered.minToLeft k l
  let b := IsCofiltered.minToRight k l
  have hfin' := overPullback_map_comp @IsFinite (A.map g) (A.map a) f hfin
  have hsurj' := overPullback_map_comp @Surjective (A.map h) (A.map b) f hsurj
  rw [← A.map_comp] at hfin' hsurj'
  rw [Subsingleton.elim (b ≫ h) (a ≫ g)] at hsurj'
  exact ⟨_, (Over.pullback (A.map (a ≫ g))).obj Y,
    (overPullback_map_terminal_iff @IsFinite _ Y).mp hfin',
    (overPullback_map_terminal_iff @Surjective _ Y).mp hsurj',
    ⟨e ≪≫ (overPullbackCompIso (A.map (a ≫ g)) (c.π.app _) _ (c.w _) Y).symm⟩⟩

/-- Let `Y` be affine over the stage `m` of a cofiltered limit of quasi-compact, quasi-separated
schemes with affine transition morphisms. If its base change to the limit is affine, so is that to
some later stage. -/
private theorem exists_isAffine_pullback_stage {I : Type u} [Category.{u} I] [IsCofiltered I]
    (A : I ⥤ Scheme.{u}) (c : Cone A) (hc : IsLimit c)
    [∀ {i j : I} (g : i ⟶ j), IsAffineHom (A.map g)] {m : I} [CompactSpace (A.obj m)]
    [QuasiSeparatedSpace (A.obj m)] {Y : Scheme.{u}} (y : Y ⟶ A.obj m) [IsAffineHom y]
    [IsAffine (pullback y (c.π.app m))] :
    ∃ a : Over m, IsAffine (pullback (A.map a.hom) y) := by
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace y
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated y
  let F := Over.pullback y ⋙ Over.forget Y
  let E : Over m ⥤ Scheme.{u} := Over.post A ⋙ F
  let g (a : Over m) : A.obj a.left ⟶ A.obj m := A.map a.hom
  have (a : Over m) : IsAffineHom (g a) := inferInstanceAs (IsAffineHom (A.map a.hom))
  let h (a : Over m) : E.obj a ⟶ Y := pullback.snd (g a) y
  have (a : Over m) : IsAffineHom (h a) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (g a) y) inferInstance
  have (a : Over m) : CompactSpace (E.obj a) := QuasiCompact.compactSpace_of_compactSpace (h a)
  have (a : Over m) : QuasiSeparatedSpace (E.obj a) := quasiSeparatedSpace_of_quasiSeparated (h a)
  have {a b : Over m} (q : a ⟶ b) : IsAffineHom (E.map q) :=
    MorphismProperty.overPullbackMap (P := @IsAffineHom) y ((Over.post A).map q)
      (inferInstanceAs (IsAffineHom (A.map q.left)))
  have : IsAffine (F.mapCone ((Over.conePost A m).obj c)).pt :=
    let p : c.pt ⟶ A.obj m := c.π.app m
    have : IsAffine (pullback y p) := ‹_›
    have h : IsAffine (pullback p y) := IsAffine.of_isIso (pullbackSymmetry p y).hom
    h
  exact Scheme.exists_isAffine_of_isLimit E _ (isLimitOfPreserves F (Over.isLimitConePost m hc))

/-- The target of a finite surjective morphism of schemes is affine when its source is affine. -/
@[stacks 01ZT]
theorem isAffine_of_finite_surjective {X S : Scheme.{u}} (f : X ⟶ S)
    [IsFinite f] [Surjective f] [IsAffine X] : IsAffine S := by
  have : QuasiSeparatedSpace S := quasiSeparatedSpace_of_surjective_universallyClosed f
  have : CompactSpace S := ⟨f.surjective.range_eq ▸ isCompact_range f.continuous⟩
  obtain ⟨X', f', _, _, hfp, _⟩ := exists_isAffine_finitePresentation_of_isFinite_surjective f
  obtain ⟨J, _, _, _, A, p, hlim, _, hA⟩ := exists_isLimit_isNoetherian S
  let c : Cone A := Cone.mk S p
  let X₀ : Over c.pt := Over.mk f'
  have : IsFinite X₀.hom := ‹IsFinite f'›
  have : Surjective X₀.hom := ‹Surjective f'›
  obtain ⟨m, Y, _, _, ⟨e⟩⟩ := exists_isFinite_surjective_model A c hlim X₀ hfp
  have : IsAffine (pullback Y.hom (c.π.app m)) :=
    @IsAffine.of_isIso _ _ ((Over.forget _).mapIso e).inv inferInstance ‹IsAffine X'›
  obtain ⟨a, _⟩ := exists_isAffine_pullback_stage A c hlim Y.hom
  have : IsFinite (pullback.fst (A.map a.hom) Y.hom) := inferInstance
  have : Surjective (pullback.fst (A.map a.hom) Y.hom) := inferInstance
  have : IsAffine (A.obj a.left) :=
    DCAG.AlgebraicGeometry.AffineFromFiniteSurjective.isAffine_of_isFinite_surjective
      (pullback.fst (A.map a.hom) Y.hom)
  have : IsAffineHom (c.π.app a.left) := isAffineHom_π_app A c hlim a.left
  exact isAffine_of_isAffineHom (c.π.app a.left)

end DCAG.AffineFromFiniteSurjective

end
