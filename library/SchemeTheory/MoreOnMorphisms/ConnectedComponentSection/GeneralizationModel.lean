/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/GeneralizationModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Monomorphism
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Etale
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.Descent.Finite
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.IsDirectedColimit
public import Preliminaries.CommutativeAlgebra.Category.Ring.FinitePresentation
public import Preliminaries.CommutativeAlgebra.ColimitPresentation.FinitePresentation
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux1
public import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux4
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Diagonal
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Flat
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Isomorphism
public import SchemeTheory.LimitsOfSchemes.FlatImageSystem
public import SchemeTheory.LimitsOfSchemes.ImageSystemComparison
public import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.MorphismsOfSchemes.Flat.SchemeTheoreticImage
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import Preliminaries.CommutativeAlgebra.Category.Ring.FiniteSubalgebras
public import SchemeTheory.LimitsOfSchemes.OverPullback
public import SchemeTheory.LimitsOfSchemes.ObjectDescent.Basic
public import SchemeTheory.MoreOnMorphisms.Section

/-!
# Noetherian models of a morphism with a section

A morphism of finite presentation to `Spec R` with a section is the base change of a morphism of
finite presentation with a section to a Noetherian scheme, which is flat if the given one is: `R` is
the filtered colimit of its subalgebras of finite type over `ℤ`, and the morphism, its flatness and
the section descend to one of these.

## Main results

* `AlgebraicGeometry.ConnectedAlongSection.exists_isNoetherian_model`

## References

* [Stacks Project, Lemma 32.10.1 (Tag 01ZM)](https://stacks.math.columbia.edu/tag/01ZM)
* [Stacks Project, Lemma 32.8.7 (Tag 04AI)](https://stacks.math.columbia.edu/tag/04AI)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace AlgebraicGeometry.ConnectedAlongSection

variable {I : Type v} [Category.{w} I] [IsCofiltered I] [EssentiallySmall.{u} I]
  {D : I ⥤ Scheme.{u}} {c : Cone D}
  [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)] [∀ i : I, IsAffine (D.obj i)]
  {X : Scheme.{u}}

/-- A morphism of finite presentation to the limit of affine schemes is the base change of a
morphism of finite presentation to one of these schemes, which is flat if the given one is. -/
private theorem exists_flat_model (hc : IsLimit c) (f : X ⟶ c.pt) (hf : FinitePresentation f) :
    ∃ (i : I) (Y : Scheme.{u}) (p : Y ⟶ D.obj i) (g : X ⟶ Y),
      FinitePresentation p ∧ (Flat f → Flat p) ∧ IsPullback g f p (c.π.app i) := by
  obtain ⟨i, Y, p, g, hp, hg⟩ :=
    AlgebraicGeometry.LimitFPObjectDescent.exists_isPullback_of_finitePresentation D c hc f hf
  by_cases h : Flat f
  swap
  · exact ⟨i, Y, p, g, hp, fun h' ↦ absurd h' h, hg⟩
  have : LocallyOfFinitePresentation p := hp.1
  have : QuasiCompact p := hp.2.1
  have : QuasiSeparated p := hp.2.2
  have : CompactSpace (Over.mk p).left := QuasiCompact.compactSpace_of_compactSpace p
  have : QuasiSeparatedSpace (Over.mk p).left := quasiSeparatedSpace_of_quasiSeparated p
  have hflat : Flat (pullback.snd p (c.π.app i)) := by
    rw [← hg.isoPullback_inv_snd]
    infer_instance
  let F : Over.mk p ⟶ Over.mk (𝟙 (D.obj i)) := Over.homMk p
  have : LocallyOfFinitePresentation F.left := hp.1
  have : MorphismProperty.RespectsIso (@Flat : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : Flat ((Over.pullback (c.π.app i)).map F).left :=
    (overPullback_map_terminal_iff @Flat _ (Over.mk p)).2 hflat
  have : CompactSpace (Over.mk (𝟙 (D.obj i))).left := inferInstanceAs (CompactSpace (D.obj i))
  have : QuasiSeparatedSpace (Over.mk (𝟙 (D.obj i))).left :=
    inferInstanceAs (QuasiSeparatedSpace (D.obj i))
  obtain ⟨k, a, ha⟩ := exists_flat_baseChange_of_limitBaseChange D c i (Over.mk p)
    (Over.mk (𝟙 (D.obj i))) F hc
  have hg' : IsPullback g f p (c.π.app k ≫ D.map a) := by rwa [c.w]
  exact ⟨k, _, pullback.snd p (D.map a), _, finitePresentation_pullback_snd _ _ hp,
    fun _ ↦ (overPullback_map_terminal_iff @Flat _ (Over.mk p)).1 ha,
    hg'.of_right' (.of_hasPullback p (D.map a))⟩

/-- A section of the base change to the limit of affine schemes of a morphism `p` locally of finite
presentation is the base change of a section of `p` after a base change to one of these schemes. -/
private theorem exists_section_model (hc : IsLimit c) {f : X ⟶ c.pt} {s : c.pt ⟶ X}
    (hsec : s ≫ f = 𝟙 c.pt) {i : I} {Y : Scheme.{u}} {p : Y ⟶ D.obj i}
    [LocallyOfFinitePresentation p] {g : X ⟶ Y} (hg : IsPullback g f p (c.π.app i)) :
    ∃ (j : I) (a : j ⟶ i) (s₀ : D.obj j ⟶ pullback p (D.map a)) (g' : X ⟶ pullback p (D.map a)),
      s₀ ≫ pullback.snd p (D.map a) = 𝟙 _ ∧
        IsPullback g' f (pullback.snd p (D.map a)) (c.π.app j) ∧ s ≫ g' = c.π.app j ≫ s₀ := by
  have : InitiallySmall.{u} (Over i) := initiallySmall_of_essentiallySmall _
  have (j : Over i) : CompactSpace ((Over.forget i ⋙ D).obj j) :=
    inferInstanceAs (CompactSpace (D.obj j.left))
  have (j : Over i) : QuasiSeparatedSpace ((Over.forget i ⋙ D).obj j) :=
    inferInstanceAs (QuasiSeparatedSpace (D.obj j.left))
  obtain ⟨j, t, ht, htp⟩ :=
    Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation_of_initiallySmall
      (Over.forget i ⋙ D) (c.whisker (Over.forget i)) {
        app := fun j ↦ D.map j.hom
        naturality := fun _ _ a ↦ by simp [← D.map_comp] } p
      ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc) (s ≫ g) (by
        ext j
        simp [hg.w, reassoc_of% hsec])
  have hR := IsPullback.of_hasPullback p (D.map j.hom)
  have hg' : IsPullback g f p (c.π.app j.left ≫ D.map j.hom) := by rwa [c.w]
  refine ⟨j.left, j.hom, pullback.lift t (𝟙 _) (htp.trans (Category.id_comp _).symm), _,
    pullback.lift_snd _ _ _, hg'.of_right' hR, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, hR.lift_fst, Category.assoc, pullback.lift_fst]
    exact ht.symm
  · rw [Category.assoc, hR.lift_snd, Category.assoc, pullback.lift_snd, reassoc_of% hsec,
      Category.comp_id]

/-- A morphism of finite presentation to `Spec R` with a section is the base change of a morphism of
finite presentation with a section to a Noetherian scheme, which is flat if the given one is. -/
theorem exists_isNoetherian_model {R : CommRingCat.{u}} (f : X ⟶ Spec R) (s : Spec R ⟶ X)
    (hsec : s ≫ f = 𝟙 _) (hf : FinitePresentation f) :
    ∃ (D₀ : ConnectedAlongSection.{u}) (g' : X ⟶ D₀.X) (g : Spec R ⟶ D₀.Y),
      IsNoetherian D₀.Y ∧ FinitePresentation D₀.f ∧ (Flat f → Flat D₀.f) ∧
        IsPullback g' f D₀.f g ∧ s ≫ g' = g ≫ D₀.s := by
  let D := R.finiteSubalgebras.op ⋙ Scheme.Spec
  let c : Cone D := Scheme.Spec.mapCone R.finiteSubalgebrasCocone.op
  have hc : IsLimit c := isLimitOfPreserves _ R.finiteSubalgebrasIsColimit.op
  have (i : (Finset R)ᵒᵖ) : IsAffine (D.obj i) := inferInstanceAs (IsAffine (Spec _))
  obtain ⟨i, Y, p, g, hp, hflat, hg⟩ := exists_flat_model hc f hf
  have := hp.1
  obtain ⟨j, a, s₀, g', hs₀, hg', hs⟩ := exists_section_model hc hsec hg
  refine ⟨⟨_, _, pullback.snd p (D.map a), s₀, hs₀⟩, g', c.π.app j, ?_,
    finitePresentation_pullback_snd _ _ hp, fun h ↦ ?_, hg', hs⟩
  · have : Algebra.FiniteType ℤ (Algebra.adjoin ℤ (j.unop : Set R)) :=
      (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset _)
    have : IsNoetherianRing (Algebra.adjoin ℤ (j.unop : Set R)) :=
      Algebra.FiniteType.isNoetherianRing ℤ _
    exact inferInstanceAs (IsNoetherian (Spec (.of (Algebra.adjoin ℤ (j.unop : Set R)))))
  · have := hflat h
    exact inferInstanceAs (Flat (pullback.snd p (D.map a)))

end AlgebraicGeometry.ConnectedAlongSection
