/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformSpaceComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowupStrictTransformSeparation
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformComposition
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformIsBlowup

/-!
# The strict transform of an algebraic space under two blowups

Let `b : A' ⟶ A` be the blowup of `A` in `Z`, `c : A'' ⟶ A'` the blowup of `A'` in `Z'`, and `Y ⊆ A`
a closed subspace with `|Y| = |Z| ∪ |b|(|Z'|)` such that `c ≫ b` is the blowup of `A` in `Y`.  For a
morphism `f : X ⟶ A`, let `X'` be the strict transform of `X` along `b`, and `X''` the strict
transform of `X'` along `c`.  Then `X''` is the strict transform of `X` along `c ≫ b` (Stacks 0868,
part (2)).

Each of the two spaces maps to the other, since neither has functions supported over `Y`.

## Main results

* `AlgebraicGeometry.Space.hasNoSectionsSupportedIn_union_of_isBlowupAlong`: functions on a blowup
  supported over the centre and over a second set.
* `AlgebraicGeometry.Space.exists_iteratedStrictTransformSpace_iso`: the iterated strict transform.

## References

* [Stacks Project, Tag 0868](https://stacks.math.columbia.edu/tag/0868)
* [Stacks Project, Tag 0862](https://stacks.math.columbia.edu/tag/0862)
* [Stacks Project, Tag 085U](https://stacks.math.columbia.edu/tag/085U)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The inverse image of a set of points under `g₁ ≫ g₂` is the inverse image under `g₁` of its
inverse image under `g₂`. -/
theorem preimage_pointsMap_comp {F G H : AlgebraicSpaces B S hS} (g₁ : F ⟶ G) (g₂ : G ⟶ H)
    (Y : Set (points B S hS H.1)) :
    pointsMap B S hS F.1 (g₁ ≫ g₂).hom ⁻¹' Y =
      pointsMap B S hS F.1 g₁.hom ⁻¹' (pointsMap B S hS G.1 g₂.hom ⁻¹' Y) := by
  rw [show (g₁ ≫ g₂).hom = g₁.hom ≫ g₂.hom from rfl, pointsMap_comp, Set.preimage_comp]

/-- Let `j : V ⟶ W` and `g : V ⟶ X₀` be étale, and let `T'` and `T` be sets of points of `W` and
`X₀` with the same inverse image in `V`.  If `𝒪_{X₀}` has no nonzero section supported on `T`, then
the restriction of `𝒪_W` to `V` has none supported on the inverse image of `T'`. -/
theorem hasNoSectionsSupportedIn_etaleModulePullback_unit
    {V W X₀ : AlgebraicSpaces B S hS} (j : V ⟶ W) (hj : IsEtale B S hS j.hom)
    (g : V ⟶ X₀) (hg : IsEtale B S hS g.hom)
    (T : Set (points B S hS X₀.1)) (T' : Set (points B S hS W.1))
    (hTT : pointsMap B S hS V.1 j.hom ⁻¹' T' = pointsMap B S hS V.1 g.hom ⁻¹' T)
    (hX₀ : HasNoSectionsSupportedIn B S hS X₀ T
      (SheafOfModules.unit (structureRingSheaf B S hS X₀))) :
    HasNoSectionsSupportedIn B S hS V (pointsMap B S hS V.1 j.hom ⁻¹' T')
      ((etaleModulePullback B S hS j hj).obj
        (SheafOfModules.unit (structureRingSheaf B S hS W))) := by
  intro U s hs
  have h1 := (sectionSupportedIn_etaleModulePullback_iff B S hS j hj T' _ U s).mp hs
  have hmem := (mem_supportedSectionsSubmodule_iff B S hS W.1 W.2 T'
    (SheafOfModules.unit (structureRingSheaf B S hS W)) _ _).2 h1
  have h2 := le_of_eq (supportedSectionsUnit_obj_postcomp B S hS j hj T' _ rfl U).symm hmem
  rw [hTT] at h2
  have h3 := le_of_eq (supportedSectionsUnit_obj_postcomp B S hS g hg T _ rfl U) h2
  exact hX₀ ((smallEtalePostcomp B S hS g hg).obj U) s
    ((mem_supportedSectionsSubmodule_iff B S hS X₀.1 X₀.2 T
      (SheafOfModules.unit (structureRingSheaf B S hS X₀)) _ _).1 h3)

/-- Let `β : W ⟶ X₀` be the blowup of `X₀` in `D`, and `T` a set of points of `X₀` such that
`𝒪_{X₀}` has no nonzero section supported on `T`.  Then `𝒪_W` has no nonzero section supported on
`β⁻¹(T) ∪ β⁻¹(D)`. -/
theorem hasNoSectionsSupportedIn_union_of_isBlowupAlong {W X₀ : AlgebraicSpaces B S hS}
    {β : W ⟶ X₀} {D : ClosedSubspaces B S hS X₀.1} (hβ : IsBlowupAlong B S hS D β)
    (T : Set (points B S hS X₀.1))
    (hT : HasNoSectionsSupportedIn B S hS X₀ T
      (SheafOfModules.unit (structureRingSheaf B S hS X₀))) :
    HasNoSectionsSupportedIn B S hS W
      (pointsMap B S hS W.1 β.hom ⁻¹' T ∪
        pointsMap B S hS W.1 β.hom ⁻¹' subspacePointSet B S hS X₀.1 D.1)
      (SheafOfModules.unit (structureRingSheaf B S hS W)) := by
  have hopen := isOpenSubspace_offCentrePreimage B S hS β D
  let j : (⟨(offCentrePreimage B S hS β D).toFunctor, hopen.1⟩ : AlgebraicSpaces B S hS) ⟶ W :=
    ObjectProperty.homMk (offCentrePreimage B S hS β D).ι
  have hj : IsEtale B S hS j.hom := isEtale_ι_of_isOpenSubspace hopen
  have : Mono j.hom := mono_of_presheaf_isOpenImmersion hopen.2
  have hrange : Set.range (pointsMap B S hS _ j.hom) =
      (pointsMap B S hS W.1 β.hom ⁻¹' subspacePointSet B S hS X₀.1 D.1)ᶜ :=
    (range_pointsMap_preimage_ι B S hS β.hom _).trans
      (congrArg _ (subspacePointSet_openComplement B S hS X₀ D))
  have hD : HasNoSectionsSupportedIn B S hS W
      (pointsMap B S hS W.1 β.hom ⁻¹' subspacePointSet B S hS X₀.1 D.1)
      (SheafOfModules.unit (structureRingSheaf B S hS W)) := by
    rw [subspacePointSet, ← range_pointsMap_preimage_ι B S hS β.hom D.1]
    exact hasNoSectionsSupportedIn_structureSheaf_of_isEffectiveCartierDivisor B S hS W _
      hβ.isPullbackDefined
  intro U s hs
  have h := (mem_supportedSectionsSubmodule_iff B S hS W.1 W.2 _ _ U s).2 hs
  rw [supportedSectionsSubmodule_union_eq_of_isEtale B S hS j hj _ _
    ((isClosed_range_pointsMap_of_isClosedImmersion B S hS X₀.2 _ D.2.2).preimage
      ((pointTopologyFamily B S hS).continuous W.2 X₀.2 β.hom))
    (fun A₀ φ hφ ↦ (factorsThrough_openSubspace_iff_points B S hS W.2
      (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS A₀) _ hopen φ).2 (hφ.trans hrange.ge))
    hrange.le _
    (hasNoSectionsSupportedIn_etaleModulePullback_unit B S hS j hj (j ≫ β)
      (isEtale_offCentrePreimage_ι_comp B S hS β D hβ) T _
      (preimage_pointsMap_comp B S hS j β T).symm hT)] at h
  exact hD U s ((mem_supportedSectionsSubmodule_iff B S hS W.1 W.2 _ _ U s).1 h)

variable {A X A' A'' : AlgebraicSpaces B S hS} (f : X ⟶ A) (b : A' ⟶ A) (c : A'' ⟶ A')

/-- Let `E` be an effective Cartier divisor on `A'`.  Then the structure sheaf of the strict
transform of `X` has no nonzero section supported over `E`. -/
theorem hasNoSectionsSupportedIn_strictTransformSpace (E : ClosedSubspaces B S hS A'.1)
    (hE : IsEffectiveCartierDivisor B S hS A' E) :
    HasNoSectionsSupportedIn B S hS (strictTransformSpace B S hS f b E.1)
      (pointsMap B S hS _ (strictTransformSpaceToBlowUp B S hS f b E.1).hom ⁻¹'
        subspacePointSet B S hS A'.1 E.1)
      (SheafOfModules.unit (structureRingSheaf B S hS (strictTransformSpace B S hS f b E.1))) := by
  have h := hasNoSectionsSupportedIn_structureSheaf_of_isEffectiveCartierDivisor B S hS _ _
    (isPullbackDefined_ι_of_definingIdealSheaf_eq_supportedSections B S hS
      (strictTransformPullback B S hS f b)
      ⟨exceptionalPreimage B S hS f b E.1, exceptionalPreimage_isClosedSubspace B S hS f b E.1 E.2⟩
      (strictTransform B S hS f b E.1)
      (isLocallyPrincipal_preimage B S hS (strictTransformPullbackToBlowUp B S hS f b) E
        (isLocallyPrincipal_definingIdealSheaf_of_isEffectiveCartierDivisor B S hS A' E hE))
      (definingIdealSheaf_strictTransform_of_isEffectiveCartierDivisor B S hS f b E hE))
  have hT := (range_pointsMap_preimage_ι B S hS (strictTransformSpaceι B S hS f b E.1).hom
    (exceptionalPreimage B S hS f b E.1)).trans
      ((congrArg (pointsMap B S hS _ (strictTransformSpaceι B S hS f b E.1).hom ⁻¹' ·)
        (exceptionalPreimageSet_eq_preimage B S hS f b E.1)).trans
          (preimage_pointsMap_comp B S hS (strictTransformSpaceι B S hS f b E.1)
            (strictTransformPullbackToBlowUp B S hS f b) _).symm)
  exact hT ▸ h

/-- Let `E` be an effective Cartier divisor on `A'`, and `g : Y ⟶ X ×_A A'` a morphism over
`d : Y ⟶ A'`.  If `𝒪_Y` has no nonzero section supported on a set that contains `d⁻¹(E)`, then `g`
factors through the strict transform of `X`. -/
private theorem exists_comp_eq_strictTransformSpaceι_of_subset (E : ClosedSubspaces B S hS A'.1)
    (hE : IsEffectiveCartierDivisor B S hS A' E) {Y : AlgebraicSpaces B S hS}
    (g : Y ⟶ strictTransformPullback B S hS f b) {d : Y ⟶ A'}
    (hd : g ≫ strictTransformPullbackToBlowUp B S hS f b = d) {T : Set (points B S hS Y.1)}
    (hT : pointsMap B S hS Y.1 d.hom ⁻¹' subspacePointSet B S hS A'.1 E.1 ⊆ T)
    (hY : HasNoSectionsSupportedIn B S hS Y T
      (SheafOfModules.unit (structureRingSheaf B S hS Y))) :
    ∃ l : Y ⟶ strictTransformSpace B S hS f b E.1,
      l ≫ strictTransformSpaceι B S hS f b E.1 = g := by
  subst hd
  refine exists_comp_eq_strictTransformSpaceι_of_hasNoSectionsSupportedIn B S hS f b E hE g
    fun W s hs ↦ hY W s fun y hy ↦ hT ?_
  rw [preimage_pointsMap_comp]
  have h := hs hy
  rwa [exceptionalPreimageSet_eq_preimage] at h

/-- The morphism from `X' ×_{A'} A''` to `X ×_A A''` is a monomorphism, for a strict transform `X'`
of `X`. -/
private theorem mono_iteratedStrictTransformSpaceMap (E : Subfunctor A'.1) :
    Mono (iteratedStrictTransformSpaceMap B S hS f b c E) := by
  have : Mono (strictTransformSpaceι B S hS f b E) :=
    (ObjectProperty.ι _).mono_of_mono_map
      (mono_of_isClosedImmersion B S hS _ (strictTransform B S hS f b E).2.2)
  have sq := AlgebraicSpaces.isPullback_fiberProduct B S hS
    (strictTransformSpaceToBlowUp B S hS f b E) c
  refine ⟨fun {W} u v h ↦ ?_⟩
  have h₁ := congrArg (· ≫ strictTransformPullbackToSource B S hS f (c ≫ b)) h
  have h₂ := congrArg (· ≫ strictTransformPullbackToBlowUp B S hS f (c ≫ b)) h
  simp only [Category.assoc, iteratedStrictTransformSpaceMap_toSource,
    iteratedStrictTransformSpaceMap_toBlowUp] at h₁ h₂
  refine sq.hom_ext ((cancel_mono (strictTransformSpaceι B S hS f b E)).1
    ((AlgebraicSpaces.isPullback_fiberProduct B S hS f b).hom_ext ?_ ?_)) h₂
  · simpa only [Category.assoc] using h₁
  · have h₃ := congrArg (· ≫ c) h₂
    simp only [Category.assoc, ← sq.w] at h₃
    simpa only [Category.assoc] using h₃

variable (Z : ClosedSubspaces B S hS A.1) (Z' : ClosedSubspaces B S hS A'.1)
  (Y : ClosedSubspaces B S hS A.1)

/-- The iterated strict transform `X''` maps to the strict transform of `X` along `c ≫ b`, over
`X ×_A A''`. -/
private theorem exists_iteratedStrictTransformSpace_hom (hb : IsBlowupAlong B S hS Z b)
    (hc : IsBlowupAlong B S hS Z' c) (hY : IsCompositeCentre B S hS b Z Z' Y)
    (hd : IsBlowupAlong B S hS Y (c ≫ b)) :
    ∃ l : strictTransformSpace B S hS
          (strictTransformSpaceToBlowUp B S hS f b (preimageClosedSubspace b Z).1) c
          (preimageClosedSubspace c Z').1 ⟶
        strictTransformSpace B S hS f (c ≫ b) (preimageClosedSubspace (c ≫ b) Y).1,
      l ≫ strictTransformSpaceι B S hS f (c ≫ b) (preimageClosedSubspace (c ≫ b) Y).1 =
        strictTransformSpaceι B S hS
            (strictTransformSpaceToBlowUp B S hS f b (preimageClosedSubspace b Z).1) c
            (preimageClosedSubspace c Z').1 ≫
          iteratedStrictTransformSpaceMap B S hS f b c (preimageClosedSubspace b Z).1 := by
  set g := strictTransformSpaceToBlowUp B S hS f b (preimageClosedSubspace b Z).1
  set i := strictTransformSpaceι B S hS g c (preimageClosedSubspace c Z').1
  have hw : (i ≫ strictTransformPullbackToSource B S hS g c) ≫ g ≫ b =
      (i ≫ strictTransformPullbackToBlowUp B S hS g c) ≫ c ≫ b := by
    refine (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b)
      (AlgebraicSpaces.isPullback_fiberProduct B S hS g c).w).trans (Category.assoc _ _ _))
  refine exists_comp_eq_strictTransformSpaceι_of_subset B S hS f (c ≫ b) _ hd.isPullbackDefined _
    (by rw [Category.assoc, iteratedStrictTransformSpaceMap_toBlowUp]) ?_
    (hasNoSectionsSupportedIn_union_of_isBlowupAlong B S hS
      (isBlowupAlong_strictTransform B S hS g c Z' hc) _
      (hasNoSectionsSupportedIn_strictTransformSpace B S hS f b _ hb.isPullbackDefined))
  rw [subspacePointSet, subspacePointSet, subspacePointSet]
  refine (congrArg _ (range_pointsMap_preimage_ι B S hS (c ≫ b).hom Y.1)).trans_subset ?_
  rw [← preimage_pointsMap_comp, ← hw, preimage_pointsMap_comp B S hS
      (i ≫ strictTransformPullbackToSource B S hS g c) (g ≫ b), preimage_pointsMap_comp B S hS g b,
    preimage_range_pointsMap_compositeCentre B S hS hb Z' Y hY, Set.preimage_union,
    Set.preimage_union]
  refine Set.union_subset_union (congrArg _ (congrArg _ ?_)).subset (congrArg _ ?_).subset
  · exact (range_pointsMap_preimage_ι B S hS b.hom Z.1).symm
  · exact (range_pointsMap_preimage_ι B S hS g.hom Z'.1).symm

/-- If `|Y| = |Z| ∪ |b|(|Z'|)`, then the inverse image of `Y` along `d ≫ c ≫ b` is the union of that
of `Z` along `d ≫ c ≫ b` and that of `Z'` along `d ≫ c`. -/
private theorem preimage_subspacePointSet_compositeCentre (hb : IsBlowupAlong B S hS Z b)
    (hY : IsCompositeCentre B S hS b Z Z' Y) {W : AlgebraicSpaces B S hS} (d : W ⟶ A'') :
    pointsMap B S hS _ d.hom ⁻¹'
        subspacePointSet B S hS A''.1 (preimageClosedSubspace (c ≫ b) Y).1 =
      pointsMap B S hS _ (d ≫ c).hom ⁻¹'
          subspacePointSet B S hS A'.1 (preimageClosedSubspace b Z).1 ∪
        pointsMap B S hS _ d.hom ⁻¹'
          subspacePointSet B S hS A''.1 (preimageClosedSubspace c Z').1 := by
  rw [preimage_pointsMap_comp B S hS d c, ← Set.preimage_union]
  refine congrArg _ ((range_pointsMap_preimage_ι B S hS (c ≫ b).hom Y.1).trans ?_)
  rw [preimage_pointsMap_comp, preimage_range_pointsMap_compositeCentre B S hS hb Z' Y hY,
    Set.preimage_union]
  exact congrArg₂ (· ∪ ·) (congrArg _ (range_pointsMap_preimage_ι B S hS b.hom Z.1).symm)
    (range_pointsMap_preimage_ι B S hS c.hom Z'.1).symm

/-- The strict transform of `X` along `c ≫ b` maps to the iterated strict transform `X''`, over
`X ×_A A''`. -/
private theorem exists_iteratedStrictTransformSpace_inv (hb : IsBlowupAlong B S hS Z b)
    (hc : IsBlowupAlong B S hS Z' c) (hY : IsCompositeCentre B S hS b Z Z' Y)
    (hd : IsBlowupAlong B S hS Y (c ≫ b)) :
    ∃ m : strictTransformSpace B S hS f (c ≫ b) (preimageClosedSubspace (c ≫ b) Y).1 ⟶
        strictTransformSpace B S hS
          (strictTransformSpaceToBlowUp B S hS f b (preimageClosedSubspace b Z).1) c
          (preimageClosedSubspace c Z').1,
      m ≫ strictTransformSpaceι B S hS
            (strictTransformSpaceToBlowUp B S hS f b (preimageClosedSubspace b Z).1) c
            (preimageClosedSubspace c Z').1 ≫
          iteratedStrictTransformSpaceMap B S hS f b c (preimageClosedSubspace b Z).1 =
        strictTransformSpaceι B S hS f (c ≫ b) (preimageClosedSubspace (c ≫ b) Y).1 := by
  have sq := AlgebraicSpaces.isPullback_fiberProduct B S hS f (c ≫ b)
  have sqb := AlgebraicSpaces.isPullback_fiberProduct B S hS f b
  set i := strictTransformSpaceι B S hS f (c ≫ b) (preimageClosedSubspace (c ≫ b) Y).1
  set d := i ≫ strictTransformPullbackToBlowUp B S hS f (c ≫ b)
  have hW := hasNoSectionsSupportedIn_strictTransformSpace B S hS f (c ≫ b) _ hd.isPullbackDefined
  have hT := preimage_subspacePointSet_compositeCentre B S hS b c Z Z' Y hb hY d
  have hw : (i ≫ strictTransformPullbackToSource B S hS f (c ≫ b)) ≫ f = (d ≫ c) ≫ b := by
    rw [Category.assoc, sq.w, Category.assoc, Category.assoc]
  obtain ⟨l, hl⟩ := exists_comp_eq_strictTransformSpaceι_of_subset B S hS f b _
    hb.isPullbackDefined (sqb.lift _ _ hw) (sqb.lift_snd _ _ hw)
    (Set.subset_union_left.trans hT.ge) hW
  have sq' := AlgebraicSpaces.isPullback_fiberProduct B S hS
    (strictTransformSpaceToBlowUp B S hS f b (preimageClosedSubspace b Z).1) c
  have hld : l ≫ strictTransformSpaceToBlowUp B S hS f b (preimageClosedSubspace b Z).1 =
      d ≫ c :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl).trans (sqb.lift_snd _ _ hw))
  obtain ⟨m, hm⟩ := exists_comp_eq_strictTransformSpaceι_of_subset B S hS _ c _
    hc.isPullbackDefined (sq'.lift l d hld) (sq'.lift_snd _ _ hld)
    (Set.subset_union_right.trans hT.ge) hW
  refine ⟨m, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ iteratedStrictTransformSpaceMap
    B S hS f b c (preimageClosedSubspace b Z).1) hm).trans (sq.hom_ext ?_ ?_))⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (iteratedStrictTransformSpaceMap_toSource B S hS f b c _)).trans
        ((sq'.lift_fst_assoc _ _ hld _).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) hl).trans (sqb.lift_fst _ _ hw)))))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (iteratedStrictTransformSpaceMap_toBlowUp B S hS f b c _)).trans (sq'.lift_snd _ _ hld))

/-- **Stacks 0868, part (2).**  Let `b : A' ⟶ A` be the blowup of `A` in `Z`, `c : A'' ⟶ A'` the
blowup of `A'` in `Z'`, and `c ≫ b` the blowup of `A` in `Y`, where `|Y| = |Z| ∪ |b|(|Z'|)`.  Then
the strict transform along `c` of the strict transform of `X` along `b` is the strict transform of
`X` along `c ≫ b`, over `X ×_A A''`. -/
theorem exists_iteratedStrictTransformSpace_iso
    (hb : IsBlowupAlong B S hS Z b) (hc : IsBlowupAlong B S hS Z' c)
    (hY : IsCompositeCentre B S hS b Z Z' Y) (hd : IsBlowupAlong B S hS Y (c ≫ b)) :
    ∃ j : strictTransformSpace B S hS (strictTransformSpaceToBlowUp B S hS f b (Z.1.preimage b.hom))
      c (Z'.1.preimage c.hom) ≅
        strictTransformSpace B S hS f (c ≫ b) (Y.1.preimage (c ≫ b).hom),
      j.hom ≫ strictTransformSpaceι B S hS f (c ≫ b) (Y.1.preimage (c ≫ b).hom) =
        (strictTransformSpaceι B S hS (strictTransformSpaceToBlowUp B S hS f b (Z.1.preimage b.hom))
        c (Z'.1.preimage c.hom)) ≫
        (iteratedStrictTransformSpaceMap B S hS f b c (Z.1.preimage b.hom)) := by
  obtain ⟨l, hl⟩ := exists_iteratedStrictTransformSpace_hom B S hS f b c Z Z' Y hb hc hY hd
  obtain ⟨m, hm⟩ := exists_iteratedStrictTransformSpace_inv B S hS f b c Z Z' Y hb hc hY hd
  have hι {P Q R : AlgebraicSpaces B S hS} (p : P ⟶ Q) (q : R ⟶ Q) (E : Subfunctor R.1) :
      Mono (strictTransformSpaceι B S hS p q E) :=
    (ObjectProperty.ι _).mono_of_mono_map
      (mono_of_isClosedImmersion B S hS _ (strictTransform B S hS p q E).2.2)
  have := mono_iteratedStrictTransformSpaceMap B S hS f b c (preimageClosedSubspace b Z).1
  have := hι (strictTransformSpaceToBlowUp B S hS f b (preimageClosedSubspace b Z).1) c
    (preimageClosedSubspace c Z').1
  have h₁ := hι f (c ≫ b) (preimageClosedSubspace (c ≫ b) Y).1
  have h₂ := mono_comp (strictTransformSpaceι B S hS
    (strictTransformSpaceToBlowUp B S hS f b (preimageClosedSubspace b Z).1) c
    (preimageClosedSubspace c Z').1)
    (iteratedStrictTransformSpaceMap B S hS f b c (preimageClosedSubspace b Z).1)
  exact ⟨⟨l, m,
    h₂.right_cancellation _ _ ((Category.assoc _ _ _).trans
      ((congrArg (l ≫ ·) hm).trans (hl.trans (Category.id_comp _).symm))),
    h₁.right_cancellation _ _ ((Category.assoc _ _ _).trans
      ((congrArg (m ≫ ·) hl).trans (hm.trans (Category.id_comp _).symm)))⟩, hl⟩

end AlgebraicGeometry.Space

end
