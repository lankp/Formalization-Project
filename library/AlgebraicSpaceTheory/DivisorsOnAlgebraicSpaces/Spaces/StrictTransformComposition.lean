/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupIsomorphismOffCentre
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.OpenOffSubspace
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformSheafBlowupComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportedSectionsUnion

/-!
# The strict transform of a module under two blowups

Let `b : A' ⟶ A` be the blowup of `A` in `Z`, and `c : A'' ⟶ A'` the blowup of `A'` in `Z'`.  Let
`Y ⊆ A` be a closed subspace with `|Y| = |Z| ∪ |b|(|Z'|)`.  Then the strict transform along `c` of
the strict transform along `b` of a module is its strict transform along `c ≫ b` and `Y` (Stacks
0868, part (1)).

## Main definitions

* `AlgebraicGeometry.Space.offExceptionalSpace`: the part of `P₁ ×_{A'} A''` over the complement of
  `Z'`.

## Main results

* `AlgebraicGeometry.Space.exists_iteratedSupportedQuotient_iso`: the quotient by the sections
  supported on a union of two sets, as an iterated quotient.
* `AlgebraicGeometry.Space.exists_iteratedStrictTransformSheaf_iso`: the iterated strict transform.
* `AlgebraicGeometry.Space.exceptionalPreimageSet_compositeCentre`: the points over `Y` are those
  over `Z` and those over `Z'`.

## References

* [Stacks Project, Tag 0868](https://stacks.math.columbia.edu/tag/0868)
* [Stacks Project, Tag 085T](https://stacks.math.columbia.edu/tag/085T)
* [Stacks Project, Tag 0862](https://stacks.math.columbia.edu/tag/0862)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {P₁ A' A'' : AlgebraicSpaces B S hS} (w : P₁ ⟶ A') (c : A'' ⟶ A')
variable (Z' : ClosedSubspaces B S hS A'.1)

/-- The inverse image in `A''` of the complement of `Z'`. -/
abbrev offCentrePreimage : Subfunctor A''.1 :=
  (openComplementOfClosedSubspace B S hS A' Z').1.preimage c.hom

/-- The part of `P₁ ×_{A'} A''` over the complement of `Z'`. -/
abbrev offExceptional : Subfunctor (strictTransformPullback B S hS w c).1 :=
  (offCentrePreimage B S hS c Z').preimage
    (strictTransformPullbackToBlowUp B S hS w c).hom

/-- The inverse image in `A''` of the complement of `Z'` is an open subspace. -/
theorem isOpenSubspace_offCentrePreimage :
    IsOpenSubspace B S hS (offCentrePreimage B S hS c Z') :=
  isOpenSubspace_preimage B S hS c.hom _ A'.2 A''.2
    (openComplementOfClosedSubspace B S hS A' Z').2

/-- The part of `P₁ ×_{A'} A''` over the complement of `Z'` is an open subspace. -/
theorem isOpenSubspace_offExceptional :
    IsOpenSubspace B S hS (offExceptional B S hS w c Z') :=
  isOpenSubspace_preimage B S hS _ _ A''.2 (strictTransformPullback B S hS w c).2
    (isOpenSubspace_offCentrePreimage B S hS c Z')

/-- The points of `P₁ ×_{A'} A''` over the complement of `Z'` are those outside the inverse image of
the exceptional divisor. -/
theorem range_pointsMap_offExceptional_ι :
    Set.range (pointsMap B S hS (offExceptional B S hS w c Z').toFunctor
        (offExceptional B S hS w c Z').ι) =
      (exceptionalPreimageSet B S hS w c (Z'.1.preimage c.hom))ᶜ := by
  rw [exceptionalPreimageSet_eq_preimage]
  change Set.range (pointsMap B S hS _ ((offCentrePreimage B S hS c Z').preimage
    (strictTransformPullbackToBlowUp B S hS w c).hom).ι) = _
  rw [range_pointsMap_preimage_ι, range_pointsMap_preimage_ι, range_pointsMap_preimage_ι]
  have hc0 : Set.range (pointsMap B S hS (openComplementOfClosedSubspace B S hS A' Z').1.toFunctor
      (openComplementOfClosedSubspace B S hS A' Z').1.ι) =
      (Set.range (pointsMap B S hS Z'.1.toFunctor Z'.1.ι))ᶜ :=
    subspacePointSet_openComplement B S hS A' Z'
  rw [hc0, Set.preimage_compl, Set.preimage_compl]

/-- Let `c` be the blowup of `A'` in `Z'`.  Then the inverse image in `A''` of the complement of
`Z'` is étale over `A'`. -/
theorem isEtale_offCentrePreimage_ι_comp (hc : IsBlowupAlong B S hS Z' c) :
    IsEtale B S hS ((offCentrePreimage B S hS c Z').ι ≫ c.hom) := by
  have hiso : IsIso ((openComplementOfClosedSubspace B S hS A' Z').1.fromPreimage c.hom) :=
    isIso_fromPreimage_openComplement hc
  rw [← (Subfunctor.isPullback_preimage c.hom (openComplementOfClosedSubspace B S hS A' Z').1).w]
  exact isEtale_comp B S hS (isEtale_of_isIso B S hS _)
    (isEtale_ι_of_isOpenSubspace (openComplementOfClosedSubspace B S hS A' Z').2)

/-- Let `c` be the blowup of `A'` in `Z'`.  Then the part of `P₁ ×_{A'} A''` over the complement of
`Z'` is étale over `P₁`. -/
theorem isEtale_offExceptional_toSource (hc : IsBlowupAlong B S hS Z' c) :
    IsEtale B S hS ((offExceptional B S hS w c Z').ι ≫
      (strictTransformPullbackToSource B S hS w c).hom) := by
  have hUopen := isOpenSubspace_offCentrePreimage B S hS c Z'
  have hVopen := isOpenSubspace_offExceptional B S hS w c Z'
  have sq1 : IsPullback (offExceptional B S hS w c Z').ι
      ((offCentrePreimage B S hS c Z').fromPreimage
        (strictTransformPullbackToBlowUp B S hS w c).hom)
      (strictTransformPullbackToBlowUp B S hS w c).hom
      (offCentrePreimage B S hS c Z').ι :=
    (Subfunctor.isPullback_preimage (strictTransformPullbackToBlowUp B S hS w c).hom
      (offCentrePreimage B S hS c Z')).flip
  have sq2 : IsPullback (strictTransformPullbackToSource B S hS w c).hom
      (strictTransformPullbackToBlowUp B S hS w c).hom w.hom c.hom :=
    AlgebraicSpaces.isPullback_hom B S hS (AlgebraicSpaces.isPullback_fiberProduct B S hS w c)
  have sqp := sq1.paste_horiz sq2
  have sqA : IsPullback
      (ObjectProperty.homMk ((offCentrePreimage B S hS c Z').fromPreimage
          (strictTransformPullbackToBlowUp B S hS w c).hom) :
        (⟨(offExceptional B S hS w c Z').toFunctor, hVopen.1⟩ : AlgebraicSpaces B S hS) ⟶
          ⟨(offCentrePreimage B S hS c Z').toFunctor, hUopen.1⟩)
      (ObjectProperty.homMk ((offExceptional B S hS w c Z').ι ≫
        (strictTransformPullbackToSource B S hS w c).hom))
      (ObjectProperty.homMk ((offCentrePreimage B S hS c Z').ι ≫ c.hom)) w :=
    IsPullback.of_map (ObjectProperty.ι _) (ObjectProperty.hom_ext _ sqp.flip.w)
      (by simpa using sqp.flip)
  exact isEtale_of_isPullback B S hS _ _ _ _ sqA
    (isEtale_offCentrePreimage_ι_comp B S hS c Z' hc)

/-- Let `T₁` be a closed set of points of `P₁`, `T` a closed set of points of `Q` that contains the
inverse image of `T₁`, and let the complement of `T` be étale over `P₁`.  Then the pullback to `Q`
of the quotient of `N` by its sections supported on `T₁` is an isomorphism outside `T`. -/
private theorem isIso_modulePullback_map_cokernelProjection_of_subset
    {Q P₁ : AlgebraicSpaces B S hS} (qq : Q ⟶ P₁) (T₁ : Set (points B S hS P₁.1))
    {T : Set (points B S hS Q.1)} (hT : IsClosed T)
    (hT₁ : pointsMap B S hS Q.1 qq.hom ⁻¹' T₁ ⊆ T)
    (hq : IsEtale B S hS (openOffSubspaceι B S hS Q T hT ≫ qq).hom)
    (N : Modules.{u, u} B S hS P₁.1 P₁.2) :
    IsIso ((modulePullback B S hS (openOffSubspaceι B S hS Q T hT)).map
      ((modulePullback B S hS qq).map
        (cokernel.π (supportedSectionsSubmodule B S hS P₁.1 P₁.2 T₁ N).ι))) := by
  refine (NatIso.isIso_map_iff (modulePullbackIsoEtaleModulePullback B S hS _
    (isEtale_openOffSubspaceι B S hS Q T hT)) _).2 ?_
  refine isIso_etaleModulePullback_map_modulePullback_map_cokernelProjection B S hS _ _ qq hq T₁ N
    (Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_)
  refine (range_pointsMap_openOffSubspaceι B S hS Q T hT).le ⟨x, rfl⟩ (hT₁ ?_)
  rwa [Set.mem_preimage, ← pointsMap_comp_apply]

/-- Let `j₂ : V₂ ⟶ Q` be a monomorphism that is étale over `P₁` and through which each morphism with
image outside `T₂` factors.  Then the open subspace of `Q` off a closed set that contains `T₂` is
étale over `P₁`. -/
private theorem isEtale_openOffSubspaceι_comp {V₂ Q P₁ : AlgebraicSpaces B S hS} (qq : Q ⟶ P₁)
    {T₂ T : Set (points B S hS Q.1)} (hT : IsClosed T) (hle : T₂ ⊆ T) (j₂ : V₂ ⟶ Q) [Mono j₂.hom]
    (hj₂q : IsEtale B S hS (j₂ ≫ qq).hom)
    (hj₂fac : ∀ {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}, IsAlgebraicSpace B S hS Y →
      ∀ f : Y ⟶ Q.1, Set.range (pointsMap B S hS Y f) ⊆ T₂ᶜ → ∃ g, g ≫ j₂.hom = f) :
    IsEtale B S hS (openOffSubspaceι B S hS Q T hT ≫ qq).hom := by
  obtain ⟨g, hg⟩ := hj₂fac (openOffSubspace B S hS Q T hT).2 (openOffSubspaceι B S hS Q T hT).hom
    (by
      rw [range_pointsMap_openOffSubspaceι]
      exact Set.compl_subset_compl.2 hle)
  change IsEtale B S hS ((openOffSubspaceι B S hS Q T hT).hom ≫ qq.hom)
  rw [← hg, Category.assoc]
  exact isEtale_comp B S hS (isEtale_of_comp_mono B S hS g j₂.hom
    (hg ▸ isEtale_openOffSubspaceι B S hS Q T hT)) hj₂q

/-- Let `qq : Q ⟶ P₁` be a morphism, `T₁` a closed set of points of `P₁` and `T₂` a closed set of
points of `Q` whose complement `V₂` is étale over `P₁`.  Then the quotient of `qq^*N` by its
sections supported on `qq⁻¹(T₁) ∪ T₂` is the quotient, by its sections supported on `T₂`, of the
pullback of the quotient of `N` by its sections supported on `T₁`, compatibly with the quotient
maps. -/
theorem exists_iteratedSupportedQuotient_iso
    {V₂ Q P₁ : AlgebraicSpaces B S hS} (qq : Q ⟶ P₁)
    (T₁ : Set (points B S hS P₁.1)) (hT₁ : IsClosed T₁)
    (T₂ : Set (points B S hS Q.1)) (hT₂ : IsClosed T₂)
    (j₂ : V₂ ⟶ Q) (hj₂ : IsEtale B S hS j₂.hom) [Mono j₂.hom]
    (hj₂range : Set.range (pointsMap B S hS V₂.1 j₂.hom) = T₂ᶜ)
    (hj₂q : IsEtale B S hS (j₂ ≫ qq).hom)
    (hj₂fac : ∀ {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}, IsAlgebraicSpace B S hS Y →
      ∀ f : Y ⟶ Q.1, Set.range (pointsMap B S hS Y f) ⊆ T₂ᶜ → ∃ g, g ≫ j₂.hom = f)
    (N : Modules.{u, u} B S hS P₁.1 P₁.2) :
    ∃ e : cokernel (supportedSectionsSubmodule B S hS Q.1 Q.2
          (pointsMap B S hS Q.1 qq.hom ⁻¹' T₁ ∪ T₂) ((modulePullback B S hS qq).obj N)).ι ≅
        cokernel (supportedSectionsSubmodule B S hS Q.1 Q.2 T₂
          ((modulePullback B S hS qq).obj
            (cokernel (supportedSectionsSubmodule B S hS P₁.1 P₁.2 T₁ N).ι))).ι,
      cokernel.π (supportedSectionsSubmodule B S hS Q.1 Q.2
            (pointsMap B S hS Q.1 qq.hom ⁻¹' T₁ ∪ T₂)
            ((modulePullback B S hS qq).obj N)).ι ≫ e.hom =
        (modulePullback B S hS qq).map
            (cokernel.π (supportedSectionsSubmodule B S hS P₁.1 P₁.2 T₁ N).ι) ≫
          cokernel.π (supportedSectionsSubmodule B S hS Q.1 Q.2 T₂
            ((modulePullback B S hS qq).obj
              (cokernel (supportedSectionsSubmodule B S hS P₁.1 P₁.2 T₁ N).ι))).ι := by
  have hT : IsClosed (pointsMap B S hS Q.1 qq.hom ⁻¹' T₁ ∪ T₂) :=
    (hT₁.preimage ((pointTopologyFamily B S hS).continuous Q.2 P₁.2 qq.hom)).union hT₂
  have hq := isEtale_openOffSubspaceι_comp B S hS qq hT Set.subset_union_right j₂ hj₂q hj₂fac
  have := isIso_modulePullback_map_cokernelProjection_of_subset B S hS qq T₁ hT
    Set.subset_union_left hq N
  have hj := isEtale_openOffSubspaceι B S hS Q _ hT
  have := isIso_modulePullback_map_cokernelπ_supportedSectionsSubmodule B S hS _ hj T₂
    (fun v hv ↦ (range_pointsMap_openOffSubspaceι B S hS Q _ hT).le ⟨v, rfl⟩ (Or.inr hv))
    ((modulePullback B S hS qq).obj
      (cokernel (supportedSectionsSubmodule B S hS P₁.1 P₁.2 T₁ N).ι))
  have := (modulePullbackAdjunction B S hS qq).leftAdjoint_preservesColimits.{u, u}
  have := Functor.map_epi (modulePullback B S hS qq)
    (cokernel.π (supportedSectionsSubmodule B S hS P₁.1 P₁.2 T₁ N).ι)
  refine exists_supportedQuotientIso _ _ (epi_comp _ _)
    (kernelSectionsSupportedIn_of_mono_modulePullback_map B S hS _ hj _ hT
      (fun A₀ ↦ factorsThrough_openOffSubspace B S hS Q _ hT
        (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS A₀)) _
      (by
        rw [Functor.map_comp]
        exact mono_comp' (IsIso.mono_of_iso _) (IsIso.mono_of_iso _))) ?_
  rw [← supportedSectionsSubmodule_union_eq_of_isEtale B S hS j₂ hj₂ _ _ hT₂
    (fun A₀ ↦ hj₂fac (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS A₀)) (by rw [hj₂range]) _
    (hasNoSectionsSupportedIn_etaleModulePullback_modulePullback B S hS j₂ hj₂ qq hj₂q T₁ _
      (hasNoSectionsSupportedIn_cokernel_supportedSectionsSubmodule B S hS P₁ T₁ hT₁ N))]
  exact hasNoSectionsSupportedIn_cokernel_supportedSectionsSubmodule B S hS Q _ hT _

/-- The part of `P₁ ×_{A'} A''` over the complement of `Z'`, as an algebraic space. -/
def offExceptionalSpace : AlgebraicSpaces B S hS :=
  ⟨(offExceptional B S hS w c Z').toFunctor, (isOpenSubspace_offExceptional B S hS w c Z').1⟩

/-- The inclusion into `P₁ ×_{A'} A''` of the part over the complement of `Z'`. -/
def offExceptionalι :
    offExceptionalSpace B S hS w c Z' ⟶ strictTransformPullback B S hS w c :=
  ObjectProperty.homMk (offExceptional B S hS w c Z').ι

/-- The inclusion of the part over the complement of `Z'` is a monomorphism. -/
instance mono_offExceptionalι : Mono (offExceptionalι B S hS w c Z').hom :=
  mono_of_presheaf_isOpenImmersion (isOpenSubspace_offExceptional B S hS w c Z').2

/-- The inclusion of the part over the complement of `Z'` is étale. -/
theorem isEtale_offExceptionalι : IsEtale B S hS (offExceptionalι B S hS w c Z').hom :=
  isEtale_ι_of_isOpenSubspace (isOpenSubspace_offExceptional B S hS w c Z')

/-- The points of the part over the complement of `Z'` are those outside the inverse image of the
exceptional divisor. -/
theorem range_pointsMap_offExceptionalι :
    Set.range (pointsMap B S hS (offExceptionalSpace B S hS w c Z').1
      (offExceptionalι B S hS w c Z').hom) =
      (exceptionalPreimageSet B S hS w c (Z'.1.preimage c.hom))ᶜ :=
  range_pointsMap_offExceptional_ι B S hS w c Z'

/-- A morphism to `P₁ ×_{A'} A''` whose image does not meet the inverse image of the exceptional
divisor factors through the part over the complement of `Z'`. -/
theorem factorsThrough_offExceptional {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) (f : Y ⟶ (strictTransformPullback B S hS w c).1)
    (hf : Set.range (pointsMap B S hS Y f) ⊆
      (exceptionalPreimageSet B S hS w c (Z'.1.preimage c.hom))ᶜ) :
    ∃ g, g ≫ (offExceptionalι B S hS w c Z').hom = f :=
  (factorsThrough_openSubspace_iff_points B S hS (strictTransformPullback B S hS w c).2 hY _
    (isOpenSubspace_offExceptional B S hS w c Z') f).2
    (by rw [range_pointsMap_offExceptional_ι]; exact hf)

/-- The points of `P₁ ×_{A'} A''` over the exceptional divisor form a closed set. -/
theorem isClosed_exceptionalPreimageSet_preimage :
    IsClosed (exceptionalPreimageSet B S hS w c (Z'.1.preimage c.hom)) :=
  isClosed_range_pointsMap_of_isClosedImmersion B S hS
    (strictTransformPullback B S hS w c).2 _
    (exceptionalPreimage_isClosedSubspace B S hS w c _
      (isClosedSubspace_preimage B S hS c.hom Z'.1 A'.2 A''.2 Z'.2)).2

/-- Let `c : A'' ⟶ A'` be the blowup of `A'` in `Z'`, `w : P₁ ⟶ A'` a morphism, `N` an
`𝒪_{P₁}`-module and `T₁` a closed set of points of `P₁`.  Let the points of `P₁ ×_{A'} A''` over
`E''` be those over `T₁` and those over `c⁻¹(Z')`.  Then the strict transform of `N` for `E''` is
the strict transform for `c⁻¹(Z')` of the quotient of `N` by its sections supported on `T₁`,
compatibly with the quotient maps. -/
theorem exists_iteratedStrictTransformSheaf_iso (hc : IsBlowupAlong B S hS Z' c)
    (E'' : Subfunctor A''.1) (T₁ : Set (points B S hS P₁.1)) (hT₁ : IsClosed T₁)
    (N : Modules.{u, u} B S hS P₁.1 P₁.2)
    (hunion : exceptionalPreimageSet B S hS w c E'' =
      pointsMap B S hS (strictTransformPullback B S hS w c).1
          (strictTransformPullbackToSource B S hS w c).hom ⁻¹' T₁ ∪
        exceptionalPreimageSet B S hS w c (Z'.1.preimage c.hom)) :
    ∃ e : strictTransformSheaf B S hS w c E'' N ≅
        strictTransformSheaf B S hS w c (Z'.1.preimage c.hom)
          (cokernel (supportedSectionsSubmodule B S hS P₁.1 P₁.2 T₁ N).ι),
      strictTransformSheafQuotient B S hS w c E'' N ≫ e.hom =
        (modulePullback B S hS (strictTransformPullbackToSource B S hS w c)).map
            (cokernel.π (supportedSectionsSubmodule B S hS P₁.1 P₁.2 T₁ N).ι) ≫
          strictTransformSheafQuotient B S hS w c (Z'.1.preimage c.hom)
            (cokernel (supportedSectionsSubmodule B S hS P₁.1 P₁.2 T₁ N).ι) := by
  have key := exists_iteratedSupportedQuotient_iso B S hS
    (strictTransformPullbackToSource B S hS w c) T₁ hT₁ _
    (isClosed_exceptionalPreimageSet_preimage B S hS w c Z')
    (offExceptionalι B S hS w c Z') (isEtale_offExceptionalι B S hS w c Z')
    (range_pointsMap_offExceptionalι B S hS w c Z')
    (isEtale_offExceptional_toSource B S hS w c Z' hc)
    (fun hY f hf ↦ factorsThrough_offExceptional B S hS w c Z' hY f hf) N
  rw [← hunion] at key
  exact key

/-- A blowup is injective on the points outside the inverse image of its centre (Stacks 085T, part
(1)). -/
theorem injOn_pointsMap_of_isBlowupAlong {A A₁ : AlgebraicSpaces B S hS}
    {Z : ClosedSubspaces B S hS A.1} {b : A₁ ⟶ A} (hb : IsBlowupAlong B S hS Z b) :
    Set.InjOn (pointsMap B S hS A₁.1 b.hom)
      (pointsMap B S hS A₁.1 b.hom ⁻¹'
        (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι))ᶜ) := by
  set U := openComplementOfClosedSubspace B S hS A Z
  have hU : Set.range (pointsMap B S hS U.1.toFunctor U.1.ι) =
      (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι))ᶜ :=
    subspacePointSet_openComplement B S hS A Z
  have hiso : IsIso (U.1.fromPreimage b.hom) := isIso_fromPreimage_openComplement hb
  rw [← hU, ← range_pointsMap_preimage_ι B S hS b.hom U.1]
  refine Function.Injective.injOn_range ?_
  rw [← pointsMap_comp, ← (Subfunctor.isPullback_preimage b.hom U.1).w, pointsMap_comp]
  refine (injective_pointsMap_of_isImmersion B S hS A.2 U.1.ι
    (isImmersion_of_isOpenImmersion B S hS U.2.2)).comp (Function.LeftInverse.injective
      (g := pointsMap B S hS U.1.toFunctor (inv (U.1.fromPreimage b.hom))) fun z ↦ ?_)
  rw [← pointsMap_comp_apply, IsIso.hom_inv_id, pointsMap_id, id_eq]

/-- Let `b : A₁ ⟶ A` be the blowup of `A` in `Z`, and `|Y| = |Z| ∪ |b|(|Z₁|)`.  Then the inverse
image of `|Y|` in `A₁` is the union of the inverse image of `|Z|` and `|Z₁|`. -/
theorem preimage_range_pointsMap_compositeCentre {A A₁ : AlgebraicSpaces B S hS}
    {Z : ClosedSubspaces B S hS A.1} {b : A₁ ⟶ A} (hb : IsBlowupAlong B S hS Z b)
    (Z₁ : ClosedSubspaces B S hS A₁.1) (Y : ClosedSubspaces B S hS A.1)
    (hY : Set.range (pointsMap B S hS Y.1.toFunctor Y.1.ι) =
      Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι) ∪
        pointsMap B S hS A₁.1 b.hom '' Set.range (pointsMap B S hS Z₁.1.toFunctor Z₁.1.ι)) :
    pointsMap B S hS A₁.1 b.hom ⁻¹' Set.range (pointsMap B S hS Y.1.toFunctor Y.1.ι) =
      pointsMap B S hS A₁.1 b.hom ⁻¹' Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι) ∪
        Set.range (pointsMap B S hS Z₁.1.toFunctor Z₁.1.ι) := by
  rw [hY, Set.preimage_union]
  refine (Set.union_subset Set.subset_union_left ?_).antisymm
    (Set.union_subset_union_right _ (Set.subset_preimage_image _ _))
  rintro t ⟨z, hz, hzt⟩
  by_cases ht : t ∈ pointsMap B S hS A₁.1 b.hom ⁻¹' Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι)
  · exact Or.inl ht
  · have hz' : z ∈ pointsMap B S hS A₁.1 b.hom ⁻¹'
        (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι))ᶜ := by
      rw [Set.mem_preimage, hzt]
      exact ht
    exact Or.inr (injOn_pointsMap_of_isBlowupAlong B S hS hb hz' ht hzt ▸ hz)

/-- The two inverse images in `P₁ ×_{A'} A''` of a set of points of `A'` are equal. -/
theorem preimage_pointsMap_toSource_eq_preimage_toBlowUp
    (X₀ : Set (points B S hS A'.1)) :
    pointsMap B S hS (strictTransformPullback B S hS w c).1
        (strictTransformPullbackToSource B S hS w c).hom ⁻¹'
      (pointsMap B S hS P₁.1 w.hom ⁻¹' X₀) =
    pointsMap B S hS (strictTransformPullback B S hS w c).1
        (strictTransformPullbackToBlowUp B S hS w c).hom ⁻¹'
      (pointsMap B S hS A''.1 c.hom ⁻¹' X₀) := by
  rw [← Set.preimage_comp, ← Set.preimage_comp, ← pointsMap_comp, ← pointsMap_comp]
  exact congrArg (fun g ↦ pointsMap B S hS (strictTransformPullback B S hS w c).1 g ⁻¹' X₀)
    (congrArg (fun φ : strictTransformPullback B S hS w c ⟶ A' ↦ φ.hom)
      (AlgebraicSpaces.isPullback_fiberProduct B S hS w c).w)

/-- Let `b : A₁ ⟶ A` be the blowup of `A` in `Z`, `c₂ : A₂ ⟶ A₁` a morphism, and
`|Y| = |Z| ∪ |b|(|Z₁|)`.  Then the points of `(X ×_A A₁) ×_{A₁} A₂` over `Y` are those over the
exceptional divisor of `b` and those over `Z₁`. -/
theorem exceptionalPreimageSet_compositeCentre {A X A₁ A₂ : AlgebraicSpaces B S hS}
    (f : X ⟶ A) {b : A₁ ⟶ A} (c₂ : A₂ ⟶ A₁)
    {Z : ClosedSubspaces B S hS A.1} (hb : IsBlowupAlong B S hS Z b)
    (Z₁ : ClosedSubspaces B S hS A₁.1) (Y : ClosedSubspaces B S hS A.1)
    (hY : Set.range (pointsMap B S hS Y.1.toFunctor Y.1.ι) =
      Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι) ∪
        pointsMap B S hS A₁.1 b.hom '' Set.range (pointsMap B S hS Z₁.1.toFunctor Z₁.1.ι)) :
    exceptionalPreimageSet B S hS (strictTransformPullbackToBlowUp B S hS f b) c₂
        (Y.1.preimage (c₂ ≫ b).hom) =
      pointsMap B S hS (strictTransformPullback B S hS
            (strictTransformPullbackToBlowUp B S hS f b) c₂).1
          (strictTransformPullbackToSource B S hS
            (strictTransformPullbackToBlowUp B S hS f b) c₂).hom ⁻¹'
        exceptionalPreimageSet B S hS f b (Z.1.preimage b.hom) ∪
      exceptionalPreimageSet B S hS (strictTransformPullbackToBlowUp B S hS f b) c₂
        (Z₁.1.preimage c₂.hom) := by
  rw [exceptionalPreimageSet_eq_preimage, exceptionalPreimageSet_eq_preimage,
    exceptionalPreimageSet_eq_preimage, range_pointsMap_preimage_ι, range_pointsMap_preimage_ι,
    range_pointsMap_preimage_ι,
    preimage_pointsMap_toSource_eq_preimage_toBlowUp B S hS
      (strictTransformPullbackToBlowUp B S hS f b) c₂
      (pointsMap B S hS A₁.1 b.hom ⁻¹' Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι)),
    show (c₂ ≫ b).hom = c₂.hom ≫ b.hom from rfl, pointsMap_comp, Set.preimage_comp,
    preimage_range_pointsMap_compositeCentre B S hS hb Z₁ Y hY, Set.preimage_union,
    Set.preimage_union]

end AlgebraicGeometry.Space
end
