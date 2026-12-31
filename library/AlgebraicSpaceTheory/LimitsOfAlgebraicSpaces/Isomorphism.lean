/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/Isomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingMorphismProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Etale
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.Dimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Surjective
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FppfCoverings

/-!
# Isomorphisms descend to a stage of a limit of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.isIso_of_isEtale_of_universallyInjective_of_isSurjective`: an étale,
  universally injective and surjective morphism is an isomorphism.
* `MorphismDescentSituation.exists_isIso_mapAt_of_siteContainsBaseChangeLimits`: if the base change
  of `f₀` to the limit is an isomorphism, then so is its base change to a stage.

## References

* [Stacks Project, Tag 0852](https://stacks.math.columbia.edu/tag/0852)
* [Stacks Project, Tag 084S](https://stacks.math.columbia.edu/tag/084S)
* [Stacks Project, Tag 05W5](https://stacks.math.columbia.edu/tag/05W5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

section Criterion

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A locally surjective monomorphism of sheaves is an isomorphism. -/
private theorem isIso_of_mono_of_isLocallySurjective
    (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    (hY : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y) (f : X ⟶ Y) (hmono : Mono f)
    (hloc : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) f) : IsIso f := by
  let J := BigFppfOver.topology B S hS
  let g : (⟨X, hX⟩ : Sheaf J (Type u)) ⟶ ⟨Y, hY⟩ := ObjectProperty.homMk f
  have : IsIso g := (Sheaf.isLocallyBijective_iff_isIso g).1
    ⟨Presheaf.isLocallyInjective_of_injective J f
      fun T ↦ (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app f).1 hmono T), hloc⟩
  exact (sheafToPresheaf J (Type u)).map_isIso g

/-- An étale, universally injective and surjective morphism of algebraic spaces is an isomorphism.
-/
@[stacks 05W5]
theorem isIso_of_isEtale_of_universallyInjective_of_isSurjective
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (he : IsEtale B S hS f) (hui : UniversallyInjective B S hS f)
    (hsurj : IsSurjective B S hS f) : IsIso f :=
  isIso_of_mono_of_isLocallySurjective B S hS hX.isSheaf hY.isSheaf f
    (mono_of_isOpenImmersion_diagonal_of_universallyInjective B S hS hX f
      (isOpenImmersion_diagonal_of_isUnramified B S hS hX hY f
        (isUnramified_of_isEtale B S hS he)) hui)
    (isLocallySurjective_of_surjective_flat_locallyOfFinitePresentation B S hS hX hY f hsurj
      (isFlat_of_isEtale B S hS he) (isLocallyOfFinitePresentation_of_isEtale B S hS he))

end Criterion

namespace MorphismDescentSituation

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
  (D : MorphismDescentSituation B S hS I)

/-- `f_i` is the base change of `f₀` along `Y_i ⟶ Y₀`. -/
theorem isPullback_mapAt (i : I) (hi : D.initial ≤ i) :
    IsPullback (pullback.snd (D.baseAtToInitial i hi) D.sourceToBase) (D.mapAt i hi) D.map₀
      (pullback.snd (D.baseAtToInitial i hi) D.targetToBase) :=
  isPullback_of_proj_eq D.sourceToBase D.targetToBase D.map₀ D.map₀_over _ (D.mapAt i hi)
    (D.mapAt_fst i hi) (D.mapAt_snd i hi)

/-- `f_j` is a base change of `f_i` for `i ≤ j`. -/
theorem exists_isPullback_mapAt_of_le {i j : I} (hi : D.initial ≤ i) (hij : i ≤ j) :
    ∃ (α : D.sourceAt j (hi.trans hij) ⟶ D.sourceAt i hi)
      (β : D.targetAt j (hi.trans hij) ⟶ D.targetAt i hi),
      IsPullback α (D.mapAt j (hi.trans hij)) (D.mapAt i hi) β := by
  have hj : D.initial ≤ j := hi.trans hij
  have htb : D.base.map (homOfLE hij).op ≫ D.baseAtToInitial i hi = D.baseAtToInitial j hj :=
    (D.base.map_comp (homOfLE hij).op (homOfLE hi).op).symm.trans
      (congrArg D.base.map (Subsingleton.elim _ _))
  have hcomm : (pullback.fst (D.baseAtToInitial j hj) D.targetToBase ≫
        D.base.map (homOfLE hij).op) ≫ D.baseAtToInitial i hi =
      pullback.snd (D.baseAtToInitial j hj) D.targetToBase ≫ D.targetToBase := by
    rw [Category.assoc, htb]
    exact pullback.condition
  have hβ : (pullback.lift _ _ hcomm : D.targetAt j hj ⟶ D.targetAt i hi) ≫
      pullback.snd (D.baseAtToInitial i hi) D.targetToBase =
      pullback.snd (D.baseAtToInitial j hj) D.targetToBase := pullback.lift_snd _ _ _
  have hs : IsPullback (pullback.snd (D.baseAtToInitial j hj) D.sourceToBase) (D.mapAt j hj)
      D.map₀ ((pullback.lift _ _ hcomm : D.targetAt j hj ⟶ D.targetAt i hi) ≫
        pullback.snd (D.baseAtToInitial i hi) D.targetToBase) := by
    rw [hβ]
    exact D.isPullback_mapAt j hj
  exact ⟨_, pullback.lift _ _ hcomm, IsPullback.of_right' hs (D.isPullback_mapAt i hi)⟩

/-- If `f_i` is étale, then so is `f_j` for `j ≥ i`. -/
theorem isEtale_mapAt_of_le {i j : I} (hi : D.initial ≤ i) (hij : i ≤ j)
    (h : IsEtale B S hS (D.mapAt i hi)) : IsEtale B S hS (D.mapAt j (hi.trans hij)) := by
  obtain ⟨α, β, hpb⟩ := D.exists_isPullback_mapAt_of_le hi hij
  have hfst : hpb.flip.isoPullback.hom ≫ pullback.fst β (D.mapAt i hi) =
      D.mapAt j (hi.trans hij) := hpb.flip.isoPullback_hom_fst
  rw [← hfst]
  exact isEtale_comp B S hS (isEtale_of_iso B S hS hpb.flip.isoPullback)
    (isEtale_pullback_fst B S hS (D.targetAt_isAlgebraicSpace j (hi.trans hij))
      (D.targetAt_isAlgebraicSpace i hi) (D.sourceAt_isAlgebraicSpace i hi) β
      (D.mapAt i hi) h)

/-- If `f_i` is universally injective, then so is `f_j` for `j ≥ i`. -/
theorem universallyInjective_mapAt_of_le {i j : I} (hi : D.initial ≤ i) (hij : i ≤ j)
    (h : UniversallyInjective B S hS (D.mapAt i hi)) :
    UniversallyInjective B S hS (D.mapAt j (hi.trans hij)) := by
  obtain ⟨α, β, hpb⟩ := D.exists_isPullback_mapAt_of_le hi hij
  exact universallyInjective_of_isPullback B S hS (D.sourceAt_isAlgebraicSpace i hi)
    (D.targetAt_isAlgebraicSpace j (hi.trans hij)) (D.targetAt_isAlgebraicSpace i hi)
    (D.mapAt i hi) β h hpb.flip

/-- If `f_i` is surjective, then so is `f_j` for `j ≥ i`. -/
theorem isSurjective_mapAt_of_le {i j : I} (hi : D.initial ≤ i) (hij : i ≤ j)
    (h : IsSurjective B S hS (D.mapAt i hi)) :
    IsSurjective B S hS (D.mapAt j (hi.trans hij)) := by
  obtain ⟨α, β, hpb⟩ := D.exists_isPullback_mapAt_of_le hi hij
  exact surjective_pointsMap_of_isPullback B S hS hpb h

/-- Let the site contain the limits of the affine base changes of the system, and let `f₀` be
locally of finite presentation. If the base change of `f₀` to the limit is an isomorphism, then so
is `f_i` for some `i`. -/
@[stacks 0852 "for limits in the site", stacks 084S "without hypothesis (a)",
  ega "IV 8.8.2.5" "f iso ⇒ f_i iso"]
theorem exists_isIso_mapAt_of_siteContainsBaseChangeLimits
    (hconv : SiteContainsBaseChangeLimits B S hS D.base) (hf : IsIso D.mapLimit)
    (hfp : IsLocallyOfFinitePresentation B S hS D.map₀) :
    ∃ (i : I) (hi : D.initial ≤ i), IsIso (D.mapAt i hi) := by
  have hEt : IsEtale B S hS D.mapLimit := isEtale_of_iso B S hS (asIso D.mapLimit)
  have hUI : UniversallyInjective B S hS D.mapLimit := universallyInjective_of_isIso B S hS _
  have hSurj : IsSurjective B S hS D.mapLimit :=
    pointsMap_surjective_of_iso B S hS (asIso D.mapLimit)
  obtain ⟨i₁, hi₁, hEt₁⟩ := D.exists_isEtale_mapAt_of_siteContainsBaseChangeLimits hconv hEt hfp
  obtain ⟨i₂, hi₂, hUI₂⟩ := D.exists_universallyInjective_mapAt_of_siteContainsBaseChangeLimits
    hconv hUI (isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS hfp)
  obtain ⟨i₃, hi₃, hSurj₃⟩ :=
    D.exists_isSurjective_mapAt_of_siteContainsBaseChangeLimits hconv hSurj hfp
  obtain ⟨k, hk₁, hk₂⟩ := directed_of (· ≤ ·) i₁ i₂
  obtain ⟨j, hjk, hj₃⟩ := directed_of (· ≤ ·) k i₃
  exact ⟨j, hi₁.trans (hk₁.trans hjk),
    isIso_of_isEtale_of_universallyInjective_of_isSurjective B S hS
      (D.sourceAt_isAlgebraicSpace j _) (D.targetAt_isAlgebraicSpace j _) _
      (D.isEtale_mapAt_of_le hi₁ (hk₁.trans hjk) hEt₁)
      (D.universallyInjective_mapAt_of_le hi₂ (hk₂.trans hjk) hUI₂)
      (D.isSurjective_mapAt_of_le hi₃ hj₃ hSurj₃)⟩

/-- If the base change of `f₀`, locally of finite presentation, to the limit is an isomorphism,
then so is `f_i` for some `i`, if the system is small for the site. -/
theorem exists_isIso_mapAt (hb : IsSiteSmall B S hS D.base) (hf : IsIso D.mapLimit)
    (hfp : IsLocallyOfFinitePresentation B S hS D.map₀) :
    ∃ (i : I) (hi : D.initial ≤ i), IsIso (D.mapAt i hi) :=
  have : Nonempty I := ⟨D.initial⟩
  D.exists_isIso_mapAt_of_siteContainsBaseChangeLimits
    (IsSiteSmall.siteContainsBaseChangeLimits B S hS D.base hb) hf hfp

end MorphismDescentSituation

end AlgebraicGeometry.Space

namespace AlgebraicGeometry.Space.MorphismDescentSystem

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
  (D : MorphismDescentSystem B S hS I)

/-- If the base change of `f₀`, locally of finite presentation, to the limit is an isomorphism,
then so is `f_i` for some `i`. -/
theorem exists_isIso_mapAt (hf : IsIso D.mapLimit)
    (hfp : IsLocallyOfFinitePresentation B S hS D.map₀) :
    ∃ (i : I) (hi : D.initial ≤ i), IsIso (D.mapAt i hi) :=
  D.toMorphismDescentSituation.exists_isIso_mapAt (IsSiteSmall.of_lt_cof_op D.indexSize) hf hfp

end AlgebraicGeometry.Space.MorphismDescentSystem
