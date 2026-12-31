/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SeparatedFromElementarySquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SectionSpaceFinitePart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.ElementaryDistinguishedSquarePushout
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Descent.SchemeProperty.UniversallyInjective
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale

/-!
# Separatedness detected by an elementary distinguished square

## Main results

* `AlgebraicGeometry.Space.isSeparated_of_elementaryDistinguishedSquare`: for an elementary
  distinguished square `(U ⊆ X, V ⟶ X)`, a morphism `X ⟶ Y` is separated if its restrictions to `U`
  and `V` are separated and the maps from `U ×_X V` to `U ×_Y V` and from `V ×_X V` to `V ×_Y V` are
  closed

## Implementation notes

The hypothesis on `V ×_X V` is needed.  Let `X` be the affine line with doubled origin over a field,
`U` the punctured line, `V` the disjoint union of the two charts and `Y` the point.  Then `U` and
`V` are separated and `U ×_X V ⟶ U ×_Y V` is a closed immersion, but `X` is not separated.

## References

* [Stacks Project, Tag 0F45](https://stacks.math.columbia.edu/tag/0F45)
-/

open CategoryTheory CategoryTheory.Limits

universe v' u' u

namespace AlgebraicGeometry.Space

section PullbackMap

variable {C : Type u'} [Category.{v'} C] [HasPullbacks C]

/-- The first projection of the map induced on fibre products by a morphism of bases. -/
@[reassoc (attr := local simp)]
private theorem mapDesc_comp_fst {X Y R T : C} (f : X ⟶ R) (g : Y ⟶ R) (i : R ⟶ T) :
    pullback.mapDesc f g i ≫ pullback.fst (f ≫ i) (g ≫ i) = pullback.fst f g := by
  rw [pullback.mapDesc, pullback.lift_fst, Category.comp_id]

/-- The second projection of the map induced on fibre products by a morphism of bases. -/
@[reassoc (attr := local simp)]
private theorem mapDesc_comp_snd {X Y R T : C} (f : X ⟶ R) (g : Y ⟶ R) (i : R ⟶ T) :
    pullback.mapDesc f g i ≫ pullback.snd (f ≫ i) (g ≫ i) = pullback.snd f g := by
  rw [pullback.mapDesc, pullback.lift_snd, Category.comp_id]

/-- For `h : Z ⟶ Y`, `a : W ⟶ X` and `g : X ⟶ Y`, the map `Z ×_Y W ⟶ Z ×_Y X` is the base change of
`a`. -/
private theorem isPullback_map_snd {W X Y Z : C} (h : Z ⟶ Y) (a : W ⟶ X) (g : X ⟶ Y) :
    IsPullback (pullback.map h (a ≫ g) h g (𝟙 Z) a (𝟙 Y) (by simp) (by simp))
      (pullback.snd h (a ≫ g)) (pullback.snd h g) a :=
  IsPullback.of_right (h₁₂ := pullback.fst h g) (h₂₂ := g) (v₁₃ := h)
    (by simpa using IsPullback.of_hasPullback h (a ≫ g)) (by simp) (IsPullback.of_hasPullback h g)

/-- For `h : Z ⟶ Y`, `a : W ⟶ X` and `g : X ⟶ Y`, the map `W ×_Y Z ⟶ X ×_Y Z` is the base change of
`a`. -/
private theorem isPullback_map_fst {W X Y Z : C} (h : Z ⟶ Y) (a : W ⟶ X) (g : X ⟶ Y) :
    IsPullback (pullback.map (a ≫ g) h g h a (𝟙 Z) (𝟙 Y) (by simp) (by simp))
      (pullback.fst (a ≫ g) h) (pullback.fst g h) a :=
  IsPullback.of_right (h₁₂ := pullback.snd g h) (h₂₂ := g) (v₁₃ := h)
    (by simpa using (IsPullback.of_hasPullback (a ≫ g) h).flip) (by simp)
    (IsPullback.of_hasPullback g h).flip

/-- For `i : U ⟶ X` and `f : V ⟶ X`, the part of `V ×_X V` over `U` is `(U ×_X V) ×_U (U ×_X V)`. -/
private theorem exists_iso_overlap {U V X : C} (i : U ⟶ X) (f : V ⟶ X) :
    ∃ e : pullback i (pullback.fst f f ≫ f) ≅ pullback (pullback.fst i f) (pullback.fst i f),
      e.hom ≫ pullback.fst _ _ ≫ pullback.snd i f = pullback.snd i _ ≫ pullback.fst f f ∧
        e.hom ≫ pullback.snd _ _ ≫ pullback.snd i f = pullback.snd i _ ≫ pullback.snd f f := by
  let l : pullback i (pullback.fst f f ≫ f) ⟶ pullback (pullback.fst i f) (pullback.fst i f) :=
    pullback.lift
      (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst f f)
        (by simp [pullback.condition]))
      (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.snd f f)
        (by rw [Category.assoc, ← pullback.condition (f := f) (g := f)]; exact pullback.condition))
          (by simp)
  let l' : pullback (pullback.fst i f) (pullback.fst i f) ⟶ pullback i (pullback.fst f f ≫ f) :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst i f)
      (pullback.lift (pullback.fst _ _ ≫ pullback.snd i f) (pullback.snd _ _ ≫ pullback.snd i f)
        (by rw [Category.assoc, Category.assoc, ← pullback.condition (f := i) (g := f),
          pullback.condition_assoc]))
      (by rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, pullback.condition])
  refine ⟨⟨l, l', ?_, ?_⟩, by simp [l], by simp [l]⟩
  · apply pullback.hom_ext
    · simp [l, l']
    · apply pullback.hom_ext <;> simp [l, l']
  · apply pullback.hom_ext <;> apply pullback.hom_ext <;> simp [l, l', pullback.condition]

end PullbackMap

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F G U V X Y P₁ P₂ V₁ V₂ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

attribute [local instance] MorphismProperty.relative_isStableUnderBaseChange
  MorphismProperty.relative_isMultiplicative

/-! ### Immersions between fibre products -/

/-- Let `p₁ : P₁ ⟶ U` and `p₂ : P₂ ⟶ U` be morphisms, `h : U ⟶ Y` a separated morphism, and `q₁ : P₁
⟶ V₁`, `q₂ : P₂ ⟶ V₂` open immersions over `Y`.  Then `P₁ ×_U P₂ ⟶ V₁ ×_Y V₂` is an immersion. -/
private theorem isImmersion_pullback_map {p₁ : P₁ ⟶ U} {p₂ : P₂ ⟶ U} {h : U ⟶ Y} {q₁ : P₁ ⟶ V₁}
    {q₂ : P₂ ⟶ V₂} {h₁ : V₁ ⟶ Y} {h₂ : V₂ ⟶ Y} (e₁ : p₁ ≫ h = q₁ ≫ h₁) (e₂ : p₂ ≫ h = q₂ ≫ h₂)
    (hh : IsSeparated B S hS h) (hq₁ : IsOpenImmersion B S hS q₁)
    (hq₂ : IsOpenImmersion B S hS q₂) :
    IsImmersion B S hS (pullback.map p₁ p₂ h₁ h₂ q₁ q₂ h e₁ e₂) := by
  have hfac : pullback.map p₁ p₂ h₁ h₂ q₁ q₂ h e₁ e₂ = pullback.mapDesc p₁ p₂ h ≫
      pullback.map (p₁ ≫ h) (p₂ ≫ h) h₁ h₂ q₁ q₂ (𝟙 Y) (by simp [e₁]) (by simp [e₂]) := by
    apply pullback.hom_ext <;> simp
  rw [hfac]
  have : MorphismProperty.IsStableUnderComposition (@IsOpenImmersion B S hS) :=
    MorphismProperty.relative_isStableUnderComposition _
  exact isImmersion_comp B S hS _ _
    (isImmersion_of_isClosedImmersion B S hS (isClosedImmersion_mapDesc B S hS p₁ p₂ h hh))
    (isImmersion_of_isOpenImmersion B S hS
      (MorphismProperty.pullbackMap (P := @IsOpenImmersion B S hS) hq₁ hq₂ e₁ e₂))

/-- The identity is an open immersion. -/
private theorem isOpenImmersion_id (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    IsOpenImmersion B S hS (𝟙 F) := by
  have : (MorphismProperty.inverseImage (@AlgebraicGeometry.IsOpenImmersion.{u})
    (BigFppfOver.toScheme B S hS)).IsMultiplicative := inferInstance
  exact MorphismProperty.id_mem (MorphismProperty.presheaf (MorphismProperty.inverseImage
    (@AlgebraicGeometry.IsOpenImmersion.{u}) (BigFppfOver.toScheme B S hS))) F

/-- Let `i : U ⟶ X` and `g : X ⟶ Y` be morphisms such that `i` is an open immersion and `i ≫ g` is
separated.  Then `U ×_X V ⟶ U ×_Y V` is an immersion for each `f : V ⟶ X`. -/
private theorem isImmersion_mapDesc {i : U ⟶ X} (f : V ⟶ X) {g : X ⟶ Y}
    (hi : IsOpenImmersion B S hS i) (hg : IsSeparated B S hS (i ≫ g)) :
    IsImmersion B S hS (pullback.mapDesc i f g) := by
  have hq : IsOpenImmersion B S hS (pullback.snd i f) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback i f) hi
  have h := isImmersion_pullback_map (p₁ := 𝟙 U) (p₂ := pullback.fst i f) (q₁ := 𝟙 U)
    (h₁ := i ≫ g) (h₂ := f ≫ g) rfl (by simp [pullback.condition_assoc]) hg
    (isOpenImmersion_id U) hq
  have hfac : pullback.mapDesc i f g = inv (pullback.snd (𝟙 U) (pullback.fst i f)) ≫
      pullback.map (𝟙 U) (pullback.fst i f) (i ≫ g) (f ≫ g) (𝟙 U) (pullback.snd i f) (i ≫ g) rfl
        (by simp [pullback.condition_assoc]) := by
    rw [IsIso.eq_inv_comp]
    apply pullback.hom_ext <;> simp [← pullback.condition]
  rw [hfac]
  exact (MorphismProperty.cancel_left_of_respectsIso (@IsImmersion B S hS) _ _).2 h

/-- Let `i : U ⟶ X` and `g : X ⟶ Y` be morphisms such that `i` is an open immersion and `i ≫ g` is
separated.  Then `V ×_X V ⟶ V ×_Y V` is an immersion on the part over `U`, for each `f : V ⟶ X`. -/
private theorem isImmersion_overlap_mapDesc {i : U ⟶ X} (f : V ⟶ X) {g : X ⟶ Y}
    (hi : IsOpenImmersion B S hS i) (hg : IsSeparated B S hS (i ≫ g)) :
    IsImmersion B S hS
      (pullback.snd i (pullback.fst f f ≫ f) ≫ pullback.mapDesc f f g) := by
  have hq : IsOpenImmersion B S hS (pullback.snd i f) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback i f) hi
  have e : pullback.fst i f ≫ i ≫ g = pullback.snd i f ≫ f ≫ g := pullback.condition_assoc _
  obtain ⟨e', h₁, h₂⟩ := exists_iso_overlap i f
  have h : pullback.snd i (pullback.fst f f ≫ f) ≫ pullback.mapDesc f f g = e'.hom ≫
      pullback.map (pullback.fst i f) (pullback.fst i f) (f ≫ g) (f ≫ g) (pullback.snd i f)
        (pullback.snd i f) (i ≫ g) e e := by
    apply pullback.hom_ext <;> simp [h₁, h₂]
  rw [h]
  exact (MorphismProperty.cancel_left_of_respectsIso (@IsImmersion B S hS) _ _).2
    (isImmersion_pullback_map e e hg hq hq)

/-- For a monomorphism `i : U ⟶ X` and `g : X ⟶ Y` with `i ≫ g` separated, `U ×_X U ⟶ U ×_Y U` is a
closed immersion. -/
private theorem isClosedImmersion_mapDesc_self (i : U ⟶ X) [Mono i] (g : X ⟶ Y)
    (hg : IsSeparated B S hS (i ≫ g)) : IsClosedImmersion B S hS (pullback.mapDesc i i g) := by
  have : IsIso (pullback.diagonal i) := (pullback.isIso_diagonal_iff i).2 inferInstance
  have h : pullback.diagonal i ≫ pullback.mapDesc i i g = pullback.diagonal (i ≫ g) := by
    apply pullback.hom_ext <;> simp
  rw [← MorphismProperty.cancel_left_of_respectsIso (@IsClosedImmersion B S hS)
    (pullback.diagonal i), h]
  exact hg

/-- If `U ×_X V ⟶ U ×_Y V` is a closed immersion, then so is `V ×_X U ⟶ V ×_Y U`. -/
private theorem isClosedImmersion_mapDesc_symm {i : U ⟶ X} {f : V ⟶ X} {g : X ⟶ Y}
    (h : IsClosedImmersion B S hS (pullback.mapDesc i f g)) :
    IsClosedImmersion B S hS (pullback.mapDesc f i g) := by
  let e : Arrow.mk (pullback.mapDesc f i g) ≅ Arrow.mk (pullback.mapDesc i f g) :=
    Arrow.isoMk (pullbackSymmetry f i) (pullbackSymmetry (f ≫ g) (i ≫ g)) (by
      apply pullback.hom_ext <;> simp)
  exact (MorphismProperty.arrow_mk_iso_iff (@IsClosedImmersion B S hS) e).2 h

/-- If `U ×_X V ⟶ U ×_Y V` is a closed immersion, then so is the base change of the diagonal of `X`
over `Y` to `U ×_Y V`. -/
private theorem isClosedImmersion_snd_diagonal {i : U ⟶ X} {f : V ⟶ X} {g : X ⟶ Y}
    (h : IsClosedImmersion B S hS (pullback.mapDesc i f g)) :
    IsClosedImmersion B S hS (pullback.snd (pullback.diagonal g)
      (pullback.map (i ≫ g) (f ≫ g) g g i f (𝟙 Y) (by simp) (by simp))) := by
  have sq := pullback_map_diagonal_isPullback i f g
  rw [← MorphismProperty.cancel_left_of_respectsIso (@IsClosedImmersion B S hS)
    sq.isoPullback.hom, sq.isoPullback_hom_snd]
  exact h

/-! ### Closed immersions and coverings -/

/-- An immersion of algebraic spaces which is a closed map is a closed immersion. -/
private theorem isClosedImmersion_of_isImmersion_of_isClosedMorphism
    (hG : IsAlgebraicSpace B S hS G) {m : F ⟶ G} (hm : IsImmersion B S hS m)
    (hc : IsClosedMorphism B S hS m) : IsClosedImmersion B S hS m := by
  let : TopologicalSpace (points B S hS F) := pointTopology B S hS F
  let : TopologicalSpace (points B S hS G) := pointTopology B S hS G
  have hc' : IsClosedMap (pointsMap B S hS F m) := hc
  exact (isClosedImmersion_iff_isClosed_range_pointsMap B S hS hG m hm).2 hc'.isClosed_range

/-- A morphism of algebraic spaces is a closed immersion if its base changes to the members of an
étale covering of the target are. -/
private theorem isClosedImmersion_of_isEtaleCovering (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (m : F ⟶ G) {I : Type}
    {T : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {t : ∀ i, T i ⟶ G}
    (hc : IsEtaleCovering B S hS T t)
    (hm : ∀ i, IsClosedImmersion B S hS (pullback.snd m (t i))) :
    IsClosedImmersion B S hS m := by
  have hc' := hc.reindex B S hS (Equiv.ulift.{u} (α := I)).surjective
  let G₀ : AlgebraicSpaces B S hS := ⟨G, hG⟩
  let m₀ : (⟨F, hF⟩ : AlgebraicSpaces B S hS) ⟶ G₀ := ObjectProperty.homMk m
  let T₀ (i : ULift.{u} I) : AlgebraicSpaces B S hS := ⟨T i.down, hc.source_isAlgebraicSpace i.down⟩
  let t₀ (i : ULift.{u} I) : T₀ i ⟶ G₀ := ObjectProperty.homMk (t i.down)
  let P : MorphismProperty (AlgebraicSpaces B S hS) := fun _ _ f ↦ IsClosedImmersion B S hS f.hom
  let E : Precoverage.ZeroHypercover.{u} (Topology.precoverage.{u, u} .fpqc B S hS) G₀ :=
    ⟨{ I₀ := ULift.{u} I, X := T₀, f := t₀ },
      ⟨_, T₀, t₀, rfl, hG, hc'.source_isAlgebraicSpace,
        isFpqcCovering_of_isEtaleCovering B S hS _ _ hc'⟩⟩
  have : P.IsLocalAtTarget (Topology.precoverage.{u, u} .fpqc B S hS) :=
    isClosedImmersion_isLocalAtTarget_fpqc B S hS
  change P m₀
  rw [MorphismProperty.IsLocalAtTarget.iff_of_zeroHypercover (P := P) E]
  intro i
  have sq := AlgebraicSpaces.isPullback_fiberProduct B S hS m₀ (t₀ i)
  have : P.RespectsIso := MorphismProperty.RespectsIso.inverseImage
    (@IsClosedImmersion B S hS) (ObjectProperty.ι _)
  rw [← P.cancel_left_of_respectsIso sq.isoPullback.hom, sq.isoPullback_hom_snd]
  exact hm i.down

/-- If étale morphisms `W i ⟶ X` cover `X`, then the fibre products of the `W i` over `Y` form an
étale covering of `X ×_Y X`. -/
private theorem isEtaleCovering_pullback_map (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (g : X ⟶ Y) {I : Type}
    {W : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {a : ∀ i, W i ⟶ X}
    (hc : IsEtaleCovering B S hS W a) :
    IsEtaleCovering B S hS (fun ij : I × I ↦ pullback (a ij.1 ≫ g) (a ij.2 ≫ g))
      (fun ij ↦ pullback.map (a ij.1 ≫ g) (a ij.2 ≫ g) g g (a ij.1) (a ij.2) (𝟙 Y)
        (by simp) (by simp)) := by
  have hW := hc.source_isAlgebraicSpace
  have hP {F G} {f : F ⟶ Y} {f' : G ⟶ Y} (hF : IsAlgebraicSpace B S hS F)
      (hG : IsAlgebraicSpace B S hS G) := isAlgebraicSpace_pullback B S hS f f' hF hG hY
  have hfac (i j : I) : pullback.map (a i ≫ g) (a j ≫ g) g g (a i) (a j) (𝟙 Y) (by simp) (by simp) =
      pullback.map (a i ≫ g) (a j ≫ g) (a i ≫ g) g (𝟙 _) (a j) (𝟙 Y) (by simp) (by simp) ≫
        pullback.map (a i ≫ g) g g g (a i) (𝟙 X) (𝟙 Y) (by simp) (by simp) := by
    apply pullback.hom_ext <;> simp
  refine ⟨hP hX hX, fun ij ↦ hP (hW ij.1) (hW ij.2), fun ij ↦ ?_, ?_⟩
  · rw [hfac]
    exact isEtale_comp B S hS
      (isEtale_of_isPullback_of_isAlgebraicSpace B S hS (isPullback_map_snd (a ij.1 ≫ g) (a ij.2) g)
        (hP (hW _) (hW _)) (hP (hW _) hX) (hW _) hX (hc.etale _))
      (isEtale_of_isPullback_of_isAlgebraicSpace B S hS (isPullback_map_fst g (a ij.1) g)
        (hP (hW _) hX) (hP hX hX) (hW _) hX (hc.etale _))
  · refine Set.eq_univ_of_forall fun z ↦ ?_
    have hs (x : points B S hS X) : ∃ i w, pointsMap B S hS (W i) (a i) w = x := by
      simpa using Set.eq_univ_iff_forall.1 hc.jointly_surjective x
    obtain ⟨i, w, hw⟩ := hs (pointsMap B S hS _ (pullback.fst g g) z)
    obtain ⟨t, rfl, -⟩ := exists_points_of_isPullback B S hS (isPullback_map_fst g (a i) g) z
      w hw.symm
    obtain ⟨j, w', hw'⟩ := hs (pointsMap B S hS _ (pullback.snd (a i ≫ g) g) t)
    obtain ⟨s, rfl, -⟩ :=
      exists_points_of_isPullback B S hS (isPullback_map_snd (a i ≫ g) (a j) g) t w' hw'.symm
    exact Set.mem_iUnion.2 ⟨(i, j), s, by rw [hfac, pointsMap_comp_apply]⟩

/-- A morphism to the target of an open immersion `r` whose points lie in the image of `r` factors
through `r`. -/
private theorem exists_comp_eq_of_range_pointsMap_subset {H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (hH : IsAlgebraicSpace B S hS H) {r : F ⟶ G} [Mono r] (hr : IsOpenImmersion B S hS r)
    {m : H ⟶ G} (hm : Set.range (pointsMap B S hS H m) ⊆ Set.range (pointsMap B S hS F r)) :
    ∃ l : H ⟶ F, l ≫ r = m := by
  let e : F ≅ (Subfunctor.range r).toFunctor := asIso (Subfunctor.toRange r)
  have he : e.hom ≫ (Subfunctor.range r).ι = r := Subfunctor.toRange_ι r
  have hD : IsOpenSubspace B S hS (Subfunctor.range r) := by
    refine ⟨isAlgebraicSpace_of_iso B S hS e hF, ?_⟩
    rw [← MorphismProperty.cancel_left_of_respectsIso (@IsOpenImmersion B S hS) e.hom, he]
    exact hr
  obtain ⟨l, hl⟩ := (factorsThrough_openSubspace_iff_points B S hS hG hH _ hD m).2 fun x hx ↦ by
    obtain ⟨y, rfl⟩ := hm hx
    exact ⟨pointsMap B S hS F e.hom y, by rw [← pointsMap_comp_apply, he]⟩
  exact ⟨l ≫ e.inv, by rw [Category.assoc, ← hl, Iso.inv_comp_eq _ |>.2 he.symm]⟩

/-- Let `m : F ⟶ G` be a closed monomorphism, `r : A ⟶ F` an open immersion such that `r ≫ m` is an
immersion, and `t : T ⟶ G` a morphism over which `F` lies in the image of `r`.  Then the base change
of `m` along `t` is a closed immersion. -/
private theorem isClosedImmersion_pullback_snd {A T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (hA : IsAlgebraicSpace B S hS A) (hT : IsAlgebraicSpace B S hS T) {m : F ⟶ G}
    (hm : IsClosedMorphism B S hS m) {r : A ⟶ F} (hr : IsOpenImmersion B S hS r)
    (hi : IsImmersion B S hS (r ≫ m)) (t : T ⟶ G)
    (hs : Set.range (pointsMap B S hS _ (pullback.fst m t)) ⊆ Set.range (pointsMap B S hS A r)) :
    IsClosedImmersion B S hS (pullback.snd m t) := by
  have : Mono r := mono_of_isOpenImmersion B S hS r hr
  obtain ⟨l, hl⟩ := exists_comp_eq_of_range_pointsMap_subset hA hF
    (isAlgebraicSpace_pullback B S hS m t hF hT hG) hr hs
  have sq : IsPullback l (pullback.snd m t) (r ≫ m) t := by
    refine ⟨⟨by rw [← Category.assoc, hl, pullback.condition]⟩,
      ⟨PullbackCone.IsLimit.mk _ (fun s ↦ pullback.lift (s.fst ≫ r) s.snd (by simp [s.condition]))
        (fun s ↦ ?_) (fun s ↦ by simp) fun s z h₁ h₂ ↦ ?_⟩⟩
    · rw [← cancel_mono r, Category.assoc, hl, pullback.lift_fst]
    · apply pullback.hom_ext
      · rw [pullback.lift_fst, ← h₁, Category.assoc, hl]
      · rw [pullback.lift_snd, h₂]
  refine (isClosedImmersion_iff_isClosed_range_pointsMap B S hS hT _
    (MorphismProperty.of_isPullback sq hi)).2 ?_
  let : TopologicalSpace (points B S hS F) := pointTopology B S hS F
  let : TopologicalSpace (points B S hS G) := pointTopology B S hS G
  let : TopologicalSpace (points B S hS T) := pointTopology B S hS T
  have hm' : IsClosedMap (pointsMap B S hS F m) := hm
  have hrange : Set.range (pointsMap B S hS _ (pullback.snd m t)) =
      pointsMap B S hS T t ⁻¹' Set.range (pointsMap B S hS F m) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨pointsMap B S hS _ (pullback.fst m t) x, by
        rw [← pointsMap_comp_apply, ← pointsMap_comp_apply, pullback.condition]⟩
    · rintro ⟨x, hx⟩
      obtain ⟨z, -, hz⟩ := exists_points_of_isPullback B S hS (IsPullback.of_hasPullback m t) x y hx
      exact ⟨z, hz⟩
  rw [hrange]
  exact hm'.isClosed_range.preimage ((pointTopologyFamily B S hS).continuous hT hG t)

/-- Let `m : F ⟶ G` be a closed monomorphism of algebraic spaces and `r i : A i ⟶ F` open immersions
which cover `F`.  If each `r i ≫ m` is an immersion, then `m` is a closed immersion. -/
private theorem isClosedImmersion_of_openCover (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (m : F ⟶ G) [Mono m] (hm : IsClosedMorphism B S hS m)
    {I : Type} [Nonempty I] {A : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {r : ∀ i, A i ⟶ F}
    (hc : IsEtaleCovering B S hS A r) (hr : ∀ i, IsOpenImmersion B S hS (r i))
    (hi : ∀ i, IsImmersion B S hS (r i ≫ m)) : IsClosedImmersion B S hS m := by
  let : TopologicalSpace (points B S hS F) := pointTopology B S hS F
  let : TopologicalSpace (points B S hS G) := pointTopology B S hS G
  let q := pointsMap B S hS F m
  let a (i : I) := Set.range (pointsMap B S hS (A i) (r i))
  have hq : IsClosedMap q := hm
  have hqi : Function.Injective q := pointsMap_injective_of_mono B S hS m
  have ha (i : I) : IsOpen (a i) := isOpen_range_pointsMap_of_isOpenImmersion B S hS (r i) (hr i)
  let O (i : I) : TopologicalSpace.Opens (points B S hS G) :=
    ⟨(q '' (a i)ᶜ)ᶜ, (hq _ (ha i).isClosed_compl).isOpen_compl⟩
  let D (i : I) := (openSubspacesOrderIso B S hS G hG).symm (O i)
  have hD (i : I) : Set.range (pointsMap B S hS _ (D i).1.ι) = (q '' (a i)ᶜ)ᶜ := by
    rw [← openSubspacesOrderIso_apply]
    exact congrArg (·.1) ((openSubspacesOrderIso B S hS G hG).apply_symm_apply (O i))
  have hcover : IsEtaleCovering B S hS (fun i ↦ (D i).1.toFunctor) (fun i ↦ (D i).1.ι) := by
    refine ⟨hG, fun i ↦ (D i).2.1, fun i ↦ isEtale_of_isOpenImmersion B S hS (D i).2.2,
      Set.eq_univ_of_forall fun y ↦ ?_⟩
    simp only [hD, Set.mem_iUnion]
    by_cases hy : y ∈ Set.range q
    · obtain ⟨x, rfl⟩ := hy
      obtain ⟨i, hx⟩ := Set.mem_iUnion.1 (Set.eq_univ_iff_forall.1 hc.jointly_surjective x)
      exact ⟨i, fun ⟨z, hz, he⟩ ↦ hz (hqi he ▸ hx)⟩
    · exact ⟨Classical.arbitrary I, fun ⟨x, _, hx⟩ ↦ hy ⟨x, hx⟩⟩
  refine isClosedImmersion_of_isEtaleCovering hF hG m hcover fun i ↦
    isClosedImmersion_pullback_snd hF hG (hc.source_isAlgebraicSpace i) (D i).2.1 hm (hr i)
      (hi i) _ ?_
  rintro _ ⟨x, rfl⟩
  by_contra hn
  have hx : pointsMap B S hS _ (D i).1.ι (pointsMap B S hS _ (pullback.snd m (D i).1.ι) x) ∈
      (q '' (a i)ᶜ)ᶜ := hD i ▸ Set.mem_range_self _
  exact hx ⟨_, hn, by simp only [q, ← pointsMap_comp_apply, pullback.condition]⟩

/-! ### The criterion -/

/-- Let `(U ⊆ X, f : V ⟶ X)` be an elementary distinguished square and `g : X ⟶ Y` a morphism which
is separated on `U` and on `V`.  If `V ×_X V ⟶ V ×_Y V` is closed, then it is a closed immersion. -/
private theorem isClosedImmersion_mapDesc_overlap (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) {U : Subfunctor X} {f : V ⟶ X} {g : X ⟶ Y}
    (hsq : IsElementaryDistinguishedSquare B S hS hX U f)
    (hU : IsSeparated B S hS (U.ι ≫ g)) (hV : IsSeparated B S hS (f ≫ g))
    (hVV : IsClosedMorphism B S hS (pullback.mapDesc f f g)) :
    IsClosedImmersion B S hS (pullback.mapDesc f f g) := by
  have hf := hsq.isAlgebraicSpace
  refine isClosedImmersion_of_openCover (isAlgebraicSpace_pullback B S hS f f hf hf hX)
    (isAlgebraicSpace_pullback B S hS (f ≫ g) (f ≫ g) hf hf hY) _ hVV
    (isEtaleCovering_overlap_of_isElementaryDistinguishedSquare B S hS hX U f hsq) ?_ ?_
  · rintro (_ | _)
    · exact isOpenImmersion_diagonal_of_isUnramified B S hS hf hX f
        (isUnramified_of_isEtale B S hS hsq.isEtale)
    · exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) hsq.isOpenSubspace.2
  · rintro (_ | _)
    · have h : pullback.diagonal f ≫ pullback.mapDesc f f g = pullback.diagonal (f ≫ g) := by
        apply pullback.hom_ext <;> simp
      exact h ▸ isImmersion_of_isClosedImmersion B S hS hV
    · exact isImmersion_overlap_mapDesc f hsq.isOpenSubspace.2 hU

/-- Let `(U ⊆ X, f : V ⟶ X)` be an elementary distinguished square and `g : X ⟶ Y` a morphism of
algebraic spaces.  If `U ⟶ Y` and `V ⟶ Y` are separated and the maps `U ×_X V ⟶ U ×_Y V` and `V ×_X
V ⟶ V ×_Y V` are closed, then `g` is separated. -/
@[stacks 0F45]
public theorem isSeparated_of_elementaryDistinguishedSquare
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X V Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (g : X ⟶ Y) (U : Subfunctor X) (f : V ⟶ X)
    (hsq : IsElementaryDistinguishedSquare B S hS hX U f)
    (hU : IsSeparated B S hS (U.ι ≫ g)) (hV : IsSeparated B S hS (f ≫ g))
    (hUV : IsClosedMorphism B S hS (pullback.mapDesc U.ι f g))
    (hVV : IsClosedMorphism B S hS (pullback.mapDesc f f g)) :
    IsSeparated B S hS g := by
  have hcX := isEtaleCovering_of_isElementaryDistinguishedSquare B S hS hX U f hsq
  have hUV' : IsClosedImmersion B S hS (pullback.mapDesc U.ι f g) :=
    isClosedImmersion_of_isImmersion_of_isClosedMorphism
      (isAlgebraicSpace_pullback B S hS _ _ hsq.isOpenSubspace.1 hsq.isAlgebraicSpace hY)
      (isImmersion_mapDesc f hsq.isOpenSubspace.2 hU) hUV
  refine isClosedImmersion_of_isEtaleCovering hX (isAlgebraicSpace_pullback B S hS g g hX hX hY)
    (pullback.diagonal g) (isEtaleCovering_pullback_map hX hY g hcX) fun ij ↦ ?_
  rcases ij with ⟨_ | _, _ | _⟩
  · exact isClosedImmersion_snd_diagonal (isClosedImmersion_mapDesc_self U.ι g hU)
  · exact isClosedImmersion_snd_diagonal hUV'
  · exact isClosedImmersion_snd_diagonal (isClosedImmersion_mapDesc_symm hUV')
  · exact isClosedImmersion_snd_diagonal
      (isClosedImmersion_mapDesc_overlap hX hY hsq hU hV hVV)

end AlgebraicGeometry.Space
