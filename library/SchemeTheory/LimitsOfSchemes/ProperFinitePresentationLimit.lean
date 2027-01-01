/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/ProperFinitePresentationLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AffineSpaceImmersion.Projective
public import SchemeTheory.LimitsOfSchemes.ChowFiniteType.Basic
public import SchemeTheory.LimitsOfSchemes.Descent.Finiteness.ClosedImmersionLimit
public import SchemeTheory.LimitsOfSchemes.RelativeApproximation.ClosedImmersionDescent

/-!
# A proper morphism as a limit of proper morphisms of finite presentation

A proper morphism `f : X ⟶ S` onto a quasi-compact, quasi-separated scheme writes `X` as the
directed inverse limit of schemes proper and of finite presentation over `S`, with every transition
morphism and every projection `X ⟶ X_i` a closed immersion.

## Main results

* `AlgebraicGeometry.exists_isLimit_isProper_finitePresentation_isClosedImmersion`: a scheme proper
  over a quasi-compact quasi-separated `S` is a directed limit of schemes proper and of finite
  presentation over `S`, with closed immersions as transition morphisms ([Stacks, Tag 09ZR]).
* `AlgebraicGeometry.exists_isClosedImmersion_isProper_finitePresentation`: the single-stage form,
  factoring `f` as a closed immersion followed by a proper morphism of finite presentation.

## References

* [Stacks Project, Tag 09ZR](https://stacks.math.columbia.edu/tag/09ZR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry

universe u

/-- Let `π ≫ a` factor as an immersion `j` followed by a separated morphism. If `ι ≫ a` and `π` are
proper, the base change of `ι` along `π` followed by `j` is a closed immersion. -/
private theorem isClosedImmersion_pullback_snd_comp {X Y Y' P S : Scheme.{u}} (ι : X ⟶ Y)
    [IsClosedImmersion ι] (a : Y ⟶ S) (π : Y' ⟶ Y) [IsProper π] (j : Y' ⟶ P) [IsImmersion j]
    (q : P ⟶ S) [IsSeparated q] (h : π ≫ a = j ≫ q) (hιa : IsProper (ι ≫ a)) :
    IsClosedImmersion (pullback.snd ι π ≫ j) := by
  have hfac : (pullback.snd ι π ≫ j) ≫ q = pullback.fst ι π ≫ ι ≫ a := by
    rw [Category.assoc, ← h, pullback.condition_assoc]
  have : IsProper ((pullback.snd ι π ≫ j) ≫ q) := hfac ▸ inferInstance
  have : IsProper (pullback.snd ι π ≫ j) := IsProper.of_comp _ q
  exact IsClosedImmersion.of_isPreimmersion _ (pullback.snd ι π ≫ j).isClosedMap.isClosed_range

/-- In an inverse system of closed subschemes of `Y` of finite presentation, the morphisms from the
base changes along `π : Y' ⟶ Y` to a scheme `P` are closed immersions at late stages if the one from
the base change of the limit is. -/
private theorem eventually_isClosedImmersion_pullback_snd_comp {X Y Y' P : Scheme.{u}} (ι : X ⟶ Y)
    (π : Y' ⟶ Y) [QuasiCompact π] [QuasiSeparated π] (j : Y' ⟶ P) [LocallyOfFiniteType j]
    [CompactSpace Y] [QuasiSeparatedSpace Y] [CompactSpace P] [QuasiSeparatedSpace P]
    {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)] (D : Iᵒᵖ ⥤ Scheme.{u})
    (t : D ⟶ (Functor.const Iᵒᵖ).obj Y) (p : (Functor.const Iᵒᵖ).obj X ⟶ D)
    (hc : IsLimit (Cone.mk X p))
    (hfac : ∀ x, p.app x ≫ t.app x = ι) [∀ x, IsClosedImmersion (t.app x)]
    (hfp : ∀ x, FinitePresentation (t.app x)) [IsClosedImmersion (pullback.snd ι π ≫ j)] :
    ∀ᶠ i in Filter.atTop, IsClosedImmersion (pullback.snd (t.app (op i)) π ≫ j) := by
  let F := Over.pullback π ⋙ Over.forget Y'
  let E := Over.lift D t
  let c : Cone (E ⋙ F) := F.mapCone (Over.liftCone D t (Cone.mk X p) ι hfac)
  let t' : E ⋙ F ⟶ (Functor.const Iᵒᵖ).obj P :=
    { app x := ((Over.pullback π).obj (E.obj x)).hom ≫ j
      naturality _ _ g := by simp [F] }
  let s (i : I) : D.obj (op i) ⟶ Y := t.app (op i)
  have (i : I) : IsClosedImmersion (s i) := inferInstanceAs (IsClosedImmersion (t.app (op i)))
  have hq (i : I) := compactSpace_and_quasiSeparatedSpace_of_hom (s i) (hfp (op i)).2
  have hq' (i : I) : CompactSpace ((E ⋙ F).obj (op i)) ∧
      QuasiSeparatedSpace ((E ⋙ F).obj (op i)) :=
    have := (hq i).1
    have := (hq i).2
    have h := (IsPullback.of_hasPullback (s i) π).flip
    compactSpace_and_quasiSeparatedSpace_of_hom (pullback.fst (s i) π)
      ⟨MorphismProperty.of_isPullback h inferInstance,
        MorphismProperty.of_isPullback h inferInstance⟩
  have (i : I) := (hq' i).1; have (i : I) := (hq' i).2
  have ⦃i k : I⦄ (h : i ≤ k) : IsClosedImmersion ((E ⋙ F).map (homOfLE h).op) := by
    have : IsClosedImmersion (D.map (homOfLE h).op ≫ t.app (op i)) := by
      simpa using inferInstanceAs (IsClosedImmersion (s k))
    exact MorphismProperty.overPullbackMap (P := @IsClosedImmersion) π (E.map (homOfLE h).op)
      (IsClosedImmersion.of_comp (D.map (homOfLE h).op) (t.app (op i)))
  have (i : I) : LocallyOfFiniteType (t'.app (op i)) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd (s i) π ≫ j))
  let g : c.pt ⟶ P := pullback.snd ι π ≫ j
  have : IsClosedImmersion g := ‹IsClosedImmersion (pullback.snd ι π ≫ j)›
  exact eventually_isClosedImmersion (E ⋙ F) t' c
    (isLimitOfPreserves F (Over.isLimitLiftCone D t _ ι hfac hc)) g
    (by ext x; exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) (Over.w _)))

/-- Let `π` be surjective and let `π ≫ a` factor as `j` followed by a proper morphism. If the base
change of `b` along `π` followed by `j` is a closed immersion, `b ≫ a` is proper. -/
private theorem isProper_comp_of_isClosedImmersion_pullback_snd {Z Y Y' P S : Scheme.{u}}
    (b : Z ⟶ Y) (a : Y ⟶ S) (π : Y' ⟶ Y) [Surjective π] (j : Y' ⟶ P) (q : P ⟶ S) [IsProper q]
    (h : π ≫ a = j ≫ q) [IsClosedImmersion (pullback.snd b π ≫ j)] [IsSeparated (b ≫ a)]
    [LocallyOfFiniteType (b ≫ a)] : IsProper (b ≫ a) := by
  have hfac : pullback.fst b π ≫ b ≫ a = (pullback.snd b π ≫ j) ≫ q := by
    rw [pullback.condition_assoc, h, Category.assoc]
  have : UniversallyClosed (pullback.fst b π ≫ b ≫ a) := by
    rw [hfac]
    infer_instance
  exact isProper_of_comp_surjective (pullback.fst b π) (b ≫ a)

private lemma isClosedImmersion_of_comp_eq {X Y Z : Scheme.{u}} {f : X ⟶ Y} (g : Y ⟶ Z)
    [IsClosedImmersion g] {h : X ⟶ Z} [IsClosedImmersion h] (e : f ≫ g = h) :
    IsClosedImmersion f :=
  have : IsClosedImmersion (f ≫ g) := e ▸ ‹_›
  IsClosedImmersion.of_comp f g

/-- A scheme proper over a quasi-compact quasi-separated scheme `S` is a directed inverse limit of
schemes proper and of finite presentation over `S`, with closed immersions as the transition
morphisms and as the projections. -/
@[stacks 09ZR]
theorem exists_isLimit_isProper_finitePresentation_isClosedImmersion
    {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    [CompactSpace S] [QuasiSeparatedSpace S] :
    ∃ (I : Type u) (_ : Preorder I) (_ : Nonempty I) (_ : IsDirected I (· ≤ ·))
      (D : Iᵒᵖ ⥤ Scheme.{u}) (t : D ⟶ (Functor.const Iᵒᵖ).obj S)
      (p : (Functor.const Iᵒᵖ).obj X ⟶ D) (_ : IsLimit (Cone.mk X p)),
      p ≫ t = (Functor.const Iᵒᵖ).map f ∧
        (∀ i, IsProper (t.app i) ∧ FinitePresentation (t.app i)) ∧
        (∀ (i j : Iᵒᵖ) (g : i ⟶ j), IsClosedImmersion (D.map g)) ∧
        (∀ i, IsClosedImmersion (p.app i)) := by
  obtain ⟨Y, a, ι, _, hafp, _, hιa⟩ :=
    exists_isClosedImmersion_into_isSeparated_finitePresentation f
  obtain ⟨_, _⟩ := compactSpace_and_quasiSeparatedSpace_of_hom a hafp.2
  obtain ⟨n, Y', π, j, _, _, _, hπa⟩ := hasChowModification_of_finitePresentation a hafp
  obtain ⟨I, _, _, _, D, t, p, hc, hcompat, hstage⟩ :=
    exists_isLimit_closedImmersion_finitePresentation ι
  have hfac (x : Iᵒᵖ) : p.app x ≫ t.app x = ι := by simpa using congr_app hcompat x
  have (x : Iᵒᵖ) : IsClosedImmersion (t.app x) := (hstage x).1
  have : QuasiSeparatedSpace (ProjectiveSpace n S) :=
    quasiSeparatedSpace_of_quasiSeparated (ProjectiveSpace n S ↘ S)
  have : IsClosedImmersion (pullback.snd ι π ≫ j) :=
    isClosedImmersion_pullback_snd_comp ι a π j (ProjectiveSpace n S ↘ S) hπa (hιa ▸ ‹_›)
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.1
    (eventually_isClosedImmersion_pullback_snd_comp ι π j D t p hc hfac fun x ↦ (hstage x).2)
  have := DCAG.Order.isDirected_Ici k
  have := DCAG.Order.final_Ici k
  let F := (Subtype.mono_coe (· ∈ Set.Ici k)).functor.op
  refine ⟨Set.Ici k, inferInstance, inferInstance, inferInstance, F ⋙ D,
    Functor.whiskerLeft F (t ≫ (Functor.const Iᵒᵖ).map a), Functor.whiskerLeft F p,
    (Functor.Initial.isLimitWhiskerEquiv F (Cone.mk X p)).symm hc, ?_, fun x ↦ ?_,
    fun _ y g ↦ isClosedImmersion_of_comp_eq (t.app (F.obj y))
      ((t.naturality (F.map g)).trans (Category.comp_id _)),
    fun x ↦ isClosedImmersion_of_comp_eq (t.app (F.obj x)) (hfac (F.obj x))⟩
  · ext x
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a) (hfac (F.obj x)) |>.trans hιa)
  · let s : D.obj (F.obj x) ⟶ Y := t.app (F.obj x)
    have : IsClosedImmersion (pullback.snd s π ≫ j) := hk x.unop.1 x.unop.2
    have hfp : FinitePresentation (s ≫ a) := (hstage (F.obj x)).2.comp hafp
    have := hfp.1
    exact ⟨isProper_comp_of_isClosedImmersion_pullback_snd s a π j _ hπa, hfp⟩

/-- A proper morphism onto a quasi-compact, quasi-separated scheme factors as a closed immersion
followed by a proper morphism of finite presentation. -/
theorem exists_isClosedImmersion_isProper_finitePresentation
    {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    [CompactSpace S] [QuasiSeparatedSpace S] :
    ∃ (X' : Scheme.{u}) (g : X' ⟶ S) (ι : X ⟶ X') (_ : IsClosedImmersion ι),
      ι ≫ g = f ∧ IsProper g ∧ FinitePresentation g := by
  obtain ⟨I, _, _, _, D, t, p, _, hcompat, hstage, _, hproj⟩ :=
    exists_isLimit_isProper_finitePresentation_isClosedImmersion f
  obtain ⟨i⟩ : Nonempty Iᵒᵖ := inferInstance
  exact ⟨D.obj i, t.app i, p.app i, hproj i,
    by simpa using congrArg (fun η ↦ η.app i) hcompat, (hstage i).1, (hstage i).2⟩

end AlgebraicGeometry
