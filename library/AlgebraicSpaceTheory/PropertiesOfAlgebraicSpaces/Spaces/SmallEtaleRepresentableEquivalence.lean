/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleRepresentableEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSite
public import SchemeTheory.EtaleCohomology.Topologies.ChangeOfSites.FppfToEtaleSquares

/-!
# The small étale site of a representable algebraic space

## Main definitions

* `CategoryTheory.yonedaCostructuredArrowOverEquiv`: the objects over a representable presheaf are
  the objects over the representing object.
* `AlgebraicGeometry.Space.representedSmallEtaleEquivalence`: the small étale site of the presheaf
  that `U` represents is equivalent to the small étale site of the scheme `U`.

## Main results

* `CategoryTheory.inducedTopology_symm_of_equivalence`: Inducing a topology along an equivalence and
  then along its inverse gives the original topology.
* `AlgebraicGeometry.Space.representedSmallEtaleEquivalence_topology`: the equivalence of the small
  étale sites of `yoneda.obj U` and of the scheme `U` identifies their topologies.

## References

* [Stacks Project, Tag 021B](https://stacks.math.columbia.edu/tag/021B)
* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v v' u u'

namespace CategoryTheory

/-- The objects over a representable presheaf are the objects over the representing object. -/
noncomputable def yonedaCostructuredArrowOverEquiv {C : Type u} [Category.{v} C] (T : C) :
    CostructuredArrow yoneda (yoneda.obj T) ≌ Over T where
  functor :=
    { obj := fun f ↦ Over.mk (yonedaEquiv f.hom)
      map := fun {X Y} g ↦ Over.homMk g.left
        ((yonedaEquiv_naturality Y.hom g.left).trans (congrArg yonedaEquiv (by simp))) }
  inverse :=
    { obj := fun f ↦ CostructuredArrow.mk (yoneda.map f.hom)
      map := fun {X Y} g ↦ CostructuredArrow.homMk g.left (by
        change yoneda.map g.left ≫ yoneda.map Y.hom = yoneda.map X.hom
        exact (yoneda.map_comp _ _).symm.trans (congrArg yoneda.map g.w)) }
  unitIso := NatIso.ofComponents (fun f ↦ CostructuredArrow.isoMk (Iso.refl _) (by
    have h : yoneda.map (yonedaEquiv f.hom) = f.hom := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_yoneda_map]
    simpa using h)) (by
      intro X Y f
      apply CostructuredArrow.hom_ext
      change f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left
      simp)
  counitIso := NatIso.ofComponents
    (fun f ↦ Over.isoMk (Iso.refl _) (by simpa using (yonedaEquiv_yoneda_map f.hom).symm))
    (by
      intro X Y f
      apply Over.OverMorphism.ext
      change f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left
      simp)
  functor_unitIso_comp := by
    intro f
    apply Over.OverMorphism.ext
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    simp

/-- The image of a sieve under an equivalence commutes with pullback. -/
private theorem sieve_functorPushforward_pullback_equivalence
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (e : C ≌ D) {X Y : C} (R : Sieve X) (f : Y ⟶ X) :
    (R.pullback f).functorPushforward e.functor =
      (R.functorPushforward e.functor).pullback (e.functor.map f) := by
  ext Z g
  simp [Sieve.mem_functorPushforward_functor, Sieve.pullback_apply]

/-- An equivalence preserves the coverings of the topology of a precoverage if it does so for those
of the precoverage. -/
private theorem coverPreserving_toGrothendieck_of_equivalence
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (e : C ≌ D) (P : Precoverage C) (K : GrothendieckTopology D)
    (h : ∀ {V : C} {R : Presieve V}, R ∈ P V →
      (Sieve.generate R).functorPushforward e.functor ∈ K (e.functor.obj V)) :
    CoverPreserving P.toGrothendieck K e.functor := by
  constructor
  intro V R hR
  induction hR with
  | of V P hP => exact h hP
  | top V => simp
  | pullback V R hR W f ih =>
      rw [sieve_functorPushforward_pullback_equivalence]
      exact K.pullback_stable (e.functor.map f) ih
  | transitive V R T hR hT ihR ihT =>
      apply K.transitive ihR
      intro W g hg
      have hg' : R.arrows (e.inverse.map g ≫ e.unitInv.app V) :=
        (Sieve.mem_functorPushforward_functor (e := e) (S := R) (f := g)).mp hg
      have hg'' : ∃ (V₀ : C) (f : V₀ ⟶ V) (k : W ⟶ e.functor.obj V₀),
          R f ∧ k ≫ e.functor.map f = g := by
        refine ⟨e.inverse.obj W, e.inverse.map g ≫ e.unitInv.app V,
          e.counitInv.app W, hg', ?_⟩
        simp [Functor.map_comp]
      obtain ⟨V₀, f, k, hf, rfl⟩ := hg''
      rw [Sieve.pullback_comp, ← sieve_functorPushforward_pullback_equivalence e T f]
      exact K.pullback_stable k (ihT hf)

/-- Inducing a topology along an equivalence and then along its inverse gives the original topology.
-/
theorem inducedTopology_symm_of_equivalence {C : Type u} [Category.{v} C] {D : Type u'}
    [Category.{v'} D] (e : C ≌ D) (K : GrothendieckTopology D) (J : GrothendieckTopology C)
    (h : e.functor.inducedTopology K = J) :
    e.symm.functor.inducedTopology J = K := by
  subst h
  ext X R
  simp only [Functor.mem_inducedTopology_iff_of_isCoverDense]
  have hEq : Sieve.functorPushforward e.functor
      (Sieve.functorPushforward e.symm.functor R) = R.pullback (e.symm.unitInv.app X) := by
    simpa only [Equivalence.symm_inverse, Equivalence.symm_functor] using
      Sieve.functorPushforward_equivalence_eq_pullback e.symm R
  rw [hEq]
  exact K.pullback_mem_iff_of_isIso (i := e.symm.unitInv.app X) (S := R)

end CategoryTheory

namespace AlgebraicGeometry.Space

universe w

variable (B : BigFppfSite.{w}) (S : Scheme.{w}) (hS : B.Contains S)

/-- A morphism to the presheaf that `U` represents is étale if and only if the morphism of schemes
is. -/
theorem etale_yonedaEquiv_iff {U : BigFppfOver B S hS}
    (V : CostructuredArrow yoneda (yoneda.obj U)) :
    Etale ((BigFppfOver.toScheme B S hS).map (yonedaEquiv V.hom)) ↔
      (MorphismProperty.inverseImage (@Etale.{w} : MorphismProperty Scheme.{w})
        (BigFppfOver.toScheme B S hS)).relative yoneda V.hom := by
  have := B.hasPullbacks_schemes
  have : PreservesLimitsOfShape WalkingCospan (BigFppfOver.forget B S hS) := inferInstance
  have : PreservesLimitsOfShape WalkingCospan B.inclusion := inferInstance
  have : PreservesLimitsOfShape WalkingCospan (BigFppfOver.toScheme B S hS) :=
    comp_preservesLimitsOfShape _ _
  have : (MorphismProperty.inverseImage (@Etale.{w} : MorphismProperty Scheme.{w})
      (BigFppfOver.toScheme B S hS)).IsStableUnderBaseChange :=
    { of_isPullback := fun h hg ↦ by
        change Etale ((BigFppfOver.toScheme B S hS).map _) at hg ⊢
        exact MorphismProperty.of_isPullback (h.map (BigFppfOver.toScheme B S hS)) hg }
  let f := yonedaEquiv V.hom
  have hmap : yoneda.map f = V.hom := yonedaEquiv.injective (by rw [yonedaEquiv_yoneda_map])
  rw [← hmap]
  refine ⟨fun hf ↦ ?_, fun hV ↦ hV.2 (𝟙 _) (𝟙 _) f (by rw [hmap]; exact IsPullback.id_horiz _)⟩
  rw [hmap] at hf
  exact MorphismProperty.relative_map (F := yoneda) hf

/-- The étale schemes over a scheme are closed under isomorphisms. -/
instance isClosedUnderIsomorphisms_isEtaleOver (U : BigFppfOver B S hS) :
    (BigEtaleOver.IsEtaleOver (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj U)
      U.left.property).IsClosedUnderIsomorphisms where
  of_iso {V W} i hV := by
    change Etale (B.inclusion.map V.hom) at hV
    change Etale (B.inclusion.map W.hom)
    have : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget U.left).map i.hom))
    rw [← Over.w i.hom, Functor.map_comp] at hV
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @Etale.{w})
      (B.inclusion.map i.hom.left) _).mp hV

/-- The small étale site of the presheaf that `U` represents is equivalent to the small étale site
of the scheme `U`. -/
noncomputable def representedSmallEtaleEquivalence (U : BigFppfOver B S hS) :
    SmallEtale B S hS (yoneda.obj U) ≌
      _root_.AlgebraicGeometry.SmallEtale (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property := by
  let e := (yonedaCostructuredArrowOverEquiv U).trans (Over.iteratedSliceEquiv U)
  let Q := BigEtaleOver.IsEtaleOver (associatedBigEtaleSite B)
    ((BigFppfOver.toScheme B S hS).obj U) U.left.property
  have hprop : Q.inverseImage e.functor = IsEtaleChart B S hS (yoneda.obj U) :=
    funext fun V ↦ propext (etale_yonedaEquiv_iff B S hS V)
  have : Q.IsClosedUnderIsomorphisms := isClosedUnderIsomorphisms_isEtaleOver B S hS U
  exact e.congrFullSubcategory hprop

/-- A family of charts of `yoneda.obj U` is a covering if and only if its image is a covering in the
small étale site of the scheme `U`. -/
private theorem representedSmallEtale_mapCovering (U : BigFppfOver B S hS)
    (E : Covering (SmallEtale B S hS (yoneda.obj U))) :
    _root_.AlgebraicGeometry.SmallEtale.IsCovering (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property
        ⟨(representedSmallEtaleEquivalence B S hS U).functor.obj E.1,
          E.2.map (representedSmallEtaleEquivalence B S hS U).functor⟩ ↔
      SmallEtale.IsCovering B S hS (yoneda.obj U) E := by
  let E' : Covering (_root_.AlgebraicGeometry.SmallEtale (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property) :=
    ⟨(representedSmallEtaleEquivalence B S hS U).functor.obj E.1,
      E.2.map (representedSmallEtaleEquivalence B S hS U).functor⟩
  let Fsrc : Covering B.Schemes :=
    ⟨(SmallEtale.toSchemes B S hS (yoneda.obj U)).obj E.1,
      E.2.map (SmallEtale.toSchemes B S hS (yoneda.obj U))⟩
  let inc := _root_.AlgebraicGeometry.SmallEtale.inclusion (associatedBigEtaleSite B)
    ((BigFppfOver.toScheme B S hS).obj U) U.left.property
  let forget := BigEtaleOver.forget (associatedBigEtaleSite B)
    ((BigFppfOver.toScheme B S hS).obj U) U.left.property
  let Etgt : PreZeroHypercover ((inc.obj E'.1).left) := E'.2.map (inc ⋙ forget)
  let Ftgt : Covering B.Schemes := ⟨(inc.obj E'.1).left, Etgt⟩
  have hfamily : Ftgt = Fsrc := by
    dsimp [Ftgt, Etgt, Fsrc, E', inc, forget, representedSmallEtaleEquivalence,
      yonedaCostructuredArrowOverEquiv]
    rfl
  change CovBounded (IsEtaleCovering (κ := B.cutoff)) B.coveringBound Ftgt ↔
    B.etaleCovering Fsrc
  rw [hfamily]
  exact (etaleBounded_eq_fppfEtaleBounded B Fsrc).symm

/-- A family in the small étale site of the scheme `U` is a covering if and only if its image in
that of `yoneda.obj U` is. -/
private theorem representedSmallEtale_mapCovering_symm (U : BigFppfOver B S hS)
    (E : Covering (_root_.AlgebraicGeometry.SmallEtale (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property)) :
    SmallEtale.IsCovering B S hS (yoneda.obj U)
        ⟨(representedSmallEtaleEquivalence B S hS U).inverse.obj E.1,
          E.2.map (representedSmallEtaleEquivalence B S hS U).inverse⟩ ↔
      _root_.AlgebraicGeometry.SmallEtale.IsCovering (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property E := by
  let e := representedSmallEtaleEquivalence B S hS U
  let E' : Covering (SmallEtale B S hS (yoneda.obj U)) :=
    ⟨e.inverse.obj E.1, E.2.map e.inverse⟩
  let E'' : Covering (_root_.AlgebraicGeometry.SmallEtale (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property) :=
    ⟨e.functor.obj E'.1, E'.2.map e.functor⟩
  let toSchemes := _root_.AlgebraicGeometry.SmallEtale.inclusion (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⋙
    BigEtaleOver.forget (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property
  let E''scheme : Covering B.Schemes :=
    ⟨toSchemes.obj E''.1, E''.2.map toSchemes⟩
  let Escheme : Covering B.Schemes := ⟨toSchemes.obj E.1, E.2.map toSchemes⟩
  have hfamily : E''scheme = Escheme := by
    dsimp [E''scheme, Escheme, E'', E', e, toSchemes, representedSmallEtaleEquivalence,
      yonedaCostructuredArrowOverEquiv]
    rfl
  refine (representedSmallEtale_mapCovering B S hS U E').symm.trans ?_
  change CovBounded (IsEtaleCovering (κ := B.cutoff)) B.coveringBound E''scheme ↔
    CovBounded (IsEtaleCovering (κ := B.cutoff)) B.coveringBound Escheme
  rw [hfamily]

/-- The functor from the small étale site of `yoneda.obj U` to that of the scheme `U` preserves
coverings. -/
theorem coverPreserving_representedSmallEtaleEquivalence (U : BigFppfOver B S hS) :
    CoverPreserving (SmallEtale.topology B S hS (yoneda.obj U))
      (_root_.AlgebraicGeometry.SmallEtale.topology (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property)
      (representedSmallEtaleEquivalence B S hS U).functor := by
  refine coverPreserving_toGrothendieck_of_equivalence (representedSmallEtaleEquivalence B S hS U)
    _ _ fun {V R} hP ↦ ?_
  obtain ⟨E, rfl, hcov⟩ := (SmallEtale.mem_precoverage_iff B S hS (yoneda.obj U)).mp hP
  rw [← Sieve.generate_map_eq_functorPushforward]
  apply Precoverage.generate_mem_toGrothendieck
  apply (_root_.AlgebraicGeometry.SmallEtale.mem_precoverage_iff
    (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj U) U.left.property).mpr
  refine ⟨E.map (representedSmallEtaleEquivalence B S hS U).functor, ?_,
    (representedSmallEtale_mapCovering B S hS U ⟨V, E⟩).mpr hcov⟩
  simp [PreZeroHypercover.presieve₀_map]

/-- The functor from the small étale site of the scheme `U` to that of `yoneda.obj U` preserves
coverings. -/
theorem coverPreserving_representedSmallEtaleEquivalence_inverse (U : BigFppfOver B S hS) :
    CoverPreserving (_root_.AlgebraicGeometry.SmallEtale.topology (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property)
      (SmallEtale.topology B S hS (yoneda.obj U))
      (representedSmallEtaleEquivalence B S hS U).inverse := by
  refine coverPreserving_toGrothendieck_of_equivalence
    (representedSmallEtaleEquivalence B S hS U).symm _ _ fun {V R} hP ↦ ?_
  obtain ⟨E, rfl, hcov⟩ := (_root_.AlgebraicGeometry.SmallEtale.mem_precoverage_iff
    (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj U) U.left.property).mp hP
  rw [← Sieve.generate_map_eq_functorPushforward]
  apply Precoverage.generate_mem_toGrothendieck
  apply (SmallEtale.mem_precoverage_iff B S hS (yoneda.obj U)).mpr
  refine ⟨E.map (representedSmallEtaleEquivalence B S hS U).inverse, ?_,
    (representedSmallEtale_mapCovering_symm B S hS U ⟨V, E⟩).mpr hcov⟩
  simp [PreZeroHypercover.presieve₀_map]

/-- The equivalence of the small étale sites of `yoneda.obj U` and of the scheme `U` identifies
their topologies. -/
theorem representedSmallEtaleEquivalence_topology (U : BigFppfOver B S hS) :
    (representedSmallEtaleEquivalence B S hS U).functor.inducedTopology
        (_root_.AlgebraicGeometry.SmallEtale.topology (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj U) U.left.property) =
      SmallEtale.topology B S hS (yoneda.obj U) := by
  let e := representedSmallEtaleEquivalence B S hS U
  let J := SmallEtale.topology B S hS (yoneda.obj U)
  let K := _root_.AlgebraicGeometry.SmallEtale.topology (associatedBigEtaleSite B)
    ((BigFppfOver.toScheme B S hS).obj U) U.left.property
  have hsym : e.inverse.inducedTopology J = K := by
    apply le_antisymm
    · intro V R hR
      rw [Functor.mem_inducedTopology_iff_of_isCoverDense] at hR
      have hF := (coverPreserving_representedSmallEtaleEquivalence B S hS U).cover_preserve hR
      have hEq : Sieve.functorPushforward e.functor
          (Sieve.functorPushforward e.inverse R) = R.pullback (e.symm.unitInv.app V) :=
        Sieve.functorPushforward_equivalence_eq_pullback e.symm R
      rw [hEq] at hF
      exact (K.pullback_mem_iff_of_isIso (i := e.symm.unitInv.app V) (S := R)).mp hF
    · exact Functor.le_inducedTopology_iff.2
        (Functor.isContinuous_iff_coverPreserving.2
          (coverPreserving_representedSmallEtaleEquivalence_inverse B S hS U))
  have htop := inducedTopology_symm_of_equivalence e.symm J K hsym
  simpa only [Equivalence.symm_functor, Equivalence.symm_inverse] using htop

end AlgebraicGeometry.Space

end
