/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoveringSieveDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.SeparatedQuasiFiniteEtaleDescent
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
import Preliminaries.Tags.StacksAttribute

/-!
# Descent of a property along a covering sieve

A property of morphisms of schemes which is Zariski local on the target and descends along the
surjective flat morphisms of finite presentation may be checked on the arrows of a covering sieve
of the big fppf site.

## Main results

* `AlgebraicGeometry.BigFppfOver.exists_mem_of_mem_topology`: through every point of the base of a
  covering sieve there passes a flat arrow of the sieve which is locally of finite presentation.
* `AlgebraicGeometry.Space.presheaf_of_coveringSieve_of_descendsAlong`: the descent of a property
  of a representable morphism of presheaves along a covering sieve.
* `AlgebraicGeometry.monomorphisms_inf_locallyOfFiniteType_descendsAlong_fppf`: the monomorphisms
  locally of finite type satisfy fppf descent.

## References

* [Stacks Project, Tag 0265](https://stacks.math.columbia.edu/tag/0265)
* [Stacks Project, Tag 02L4](https://stacks.math.columbia.edu/tag/02L4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-! ### Descent along a jointly surjective family -/

/-- A property which respects isomorphisms holds for the second projection of a fibre product if it
holds for that of another fibre product of the same morphisms. -/
private theorem snd_of_isPullback_of_isPullback {C : Type*} [Category C] {P : MorphismProperty C}
    [P.RespectsIso] {X Y Z A A' : C} {f : X ⟶ Z} {g : Y ⟶ Z} {fst : A ⟶ X} {snd : A ⟶ Y}
    {fst' : A' ⟶ X} {snd' : A' ⟶ Y} (h : IsPullback fst snd f g) (h' : IsPullback fst' snd' f g)
    (hP : P snd) : P snd' := by
  rw [← h'.isoIsPullback_hom_snd _ _ h]
  exact MorphismProperty.RespectsIso.precomp P _ _ hP

/-- Let `Q` be Zariski local on the target and satisfy fppf descent, and let `w : Z ⟶ a` be a
morphism of schemes. If through every point of `a` there passes a flat morphism locally of finite
presentation along which a base change of `w` has `Q`, then `w` has `Q`. -/
theorem of_jointlySurjective_flat_locallyOfFinitePresentation
    {Q : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget Q]
    [Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    {a Z : Scheme.{u}} (w : Z ⟶ a)
    (H : ∀ x : a, ∃ (b : Scheme.{u}) (q : b ⟶ a) (c : Scheme.{u}) (p₁ : c ⟶ Z) (p₂ : c ⟶ b),
      IsPullback p₁ p₂ w q ∧ Flat q ∧ LocallyOfFinitePresentation q ∧
        x ∈ Set.range q.base ∧ Q p₂) :
    Q w := by
  have _hfls : IsZariskiLocalAtSource (@Flat.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Flat)
  have _hfps : IsZariskiLocalAtSource (@LocallyOfFinitePresentation.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FinitePresentation)
  choose b q c p₁ p₂ hsq hflat hlofp hmem hQ using H
  have hQ' : ∀ x : a, Q (pullback.fst (q x) w) := fun x ↦
    snd_of_isPullback_of_isPullback (hsq x) (IsPullback.of_hasPullback (q x) w).flip (hQ x)
  have hsurj : Surjective (Sigma.desc q) :=
    Surjective.sigmaDesc_of_union_range_eq_univ
      (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨x, hmem x⟩)
  have hfl : Flat (Sigma.desc q) := IsZariskiLocalAtSource.sigmaDesc hflat
  have hfp : LocallyOfFinitePresentation (Sigma.desc q) :=
    IsZariskiLocalAtSource.sigmaDesc hlofp
  have hpieces : ∀ x : a,
      Q (pullback.snd (pullback.fst (Sigma.desc q) w) (Sigma.ι b x)) := by
    intro x
    have hpaste := (IsPullback.of_hasPullback (pullback.fst (Sigma.desc q) w)
      (Sigma.ι b x)).paste_horiz (IsPullback.of_hasPullback (Sigma.desc q) w).flip
    rw [Sigma.ι_comp_desc] at hpaste
    exact snd_of_isPullback_of_isPullback (IsPullback.of_hasPullback (q x) w).flip hpaste (hQ' x)
  refine MorphismProperty.of_pullback_fst_of_descendsAlong
    (Q := (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}))
    ⟨⟨hsurj, hfl⟩, hfp⟩ ?_
  exact IsZariskiLocalAtTarget.of_openCover (𝒰 := sigmaOpenCover b) fun i ↦ hpieces i

/-! ### Covering sieves of the big fppf site are jointly surjective -/

namespace BigFppfSite

/-- Through every point of the base of a covering sieve of a big fppf site there passes a flat
arrow of the sieve which is locally of finite presentation. -/
theorem exists_mem_of_mem_topology (B : BigFppfSite.{u}) {X : B.Schemes} {T : Sieve X}
    (hT : T ∈ B.topology X) (x : B.inclusion.obj X) :
    ∃ (Y : B.Schemes) (q : Y ⟶ X), T q ∧ Flat (B.inclusion.map q) ∧
      LocallyOfFinitePresentation (B.inclusion.map q) ∧
      x ∈ Set.range (B.inclusion.map q).base := by
  obtain ⟨E, hE, hET⟩ := Space.exists_covering_refining_sieve B hT
  have h := hE.1
  rw [AlgebraicGeometry.IsFppfCovering, Precoverage.mem_comap_iff,
    ← PreZeroHypercover.presieve₀_map, Scheme.fppfPrecoverage,
    PreZeroHypercover.presieve₀, Scheme.ofArrows_mem_precoverage_iff] at h
  obtain ⟨i, y, hy⟩ := h.1 x
  exact ⟨E.X i, E.f i, hET _ _ ⟨i⟩, (h.2 i).1, (h.2 i).2, y, hy⟩

end BigFppfSite

namespace BigFppfOver

/-- Through every point of the base of a covering sieve of the big fppf site of `S` there passes a
flat arrow of the sieve which is locally of finite presentation. -/
theorem exists_mem_of_mem_topology (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {a : BigFppfOver B S hS} {T : Sieve a} (hT : T ∈ BigFppfOver.topology B S hS a)
    (x : (BigFppfOver.toScheme B S hS).obj a) :
    ∃ (c : BigFppfOver B S hS) (q : c ⟶ a), T q ∧
      Flat ((BigFppfOver.toScheme B S hS).map q) ∧
      LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map q) ∧
      x ∈ Set.range ((BigFppfOver.toScheme B S hS).map q).base := by
  rw [GrothendieckTopology.mem_over_iff] at hT
  obtain ⟨Y, q, hq, hqf, hqp, hx⟩ := B.exists_mem_of_mem_topology hT x
  exact ⟨Over.mk (q ≫ a.hom), Over.homMk q, (Sieve.overEquiv_iff T q).1 hq, hqf, hqp, hx⟩

end BigFppfOver

/-! ### Descent of monomorphisms -/

/-- Monomorphisms of schemes satisfy fppf descent. See also [EGA, IV 2.7.1]. -/
@[sga "3 IV 2.4" "(a)"]
theorem monomorphisms_descendsAlong_fppf :
    (MorphismProperty.monomorphisms Scheme.{u}).DescendsAlong
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
  have _h1 : MorphismProperty.IsStableUnderBaseChange
      (@Surjective.{u} ⊓ @Flat : MorphismProperty Scheme.{u}) := .inf
  have _h2 : MorphismProperty.IsStableUnderBaseChange
      (@Surjective.{u} ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) := .inf
  have _hm : (MorphismProperty.monomorphisms Scheme.{u}).DescendsAlong
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
    MorphismProperty.diagonal_isomorphisms (C := Scheme.{u}).symm ▸ inferInstance
  descendsAlong_fppf_of_descendsAlong_fpqc _

/-- Monomorphisms locally of finite type satisfy fppf descent. -/
theorem monomorphisms_inf_locallyOfFiniteType_descendsAlong_fppf :
    MorphismProperty.DescendsAlong
      (MorphismProperty.monomorphisms Scheme.{u} ⊓ @LocallyOfFiniteType)
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
  have _hm := monomorphisms_descendsAlong_fppf.{u}
  have _hl : IsZariskiLocalAtTarget (@LocallyOfFiniteType.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.FiniteType)
  have _hd : MorphismProperty.DescendsAlong (@LocallyOfFiniteType.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    descendsAlong_fppf_of_descendsAlong_fpqc _
  MorphismProperty.DescendsAlong.inf

/-- Monomorphisms locally of finite type are Zariski local on the target. -/
theorem monomorphisms_inf_locallyOfFiniteType_isZariskiLocalAtTarget :
    IsZariskiLocalAtTarget
      (MorphismProperty.monomorphisms Scheme.{u} ⊓ @LocallyOfFiniteType) :=
  have _hl : IsZariskiLocalAtTarget (@LocallyOfFiniteType.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.FiniteType)
  MorphismProperty.IsLocalAtTarget.inf _ _

/-- A monomorphism of schemes which is locally of finite type is separated and locally
quasi-finite. -/
theorem monomorphisms_inf_locallyOfFiniteType_le :
    (MorphismProperty.monomorphisms Scheme.{u} ⊓ @LocallyOfFiniteType) ≤
      (@IsSeparated.{u} ⊓ @LocallyQuasiFinite ⊓ @LocallyOfFiniteType :
        MorphismProperty Scheme.{u}) := by
  intro _ _ f hf
  have h₁ : Mono f := hf.1
  have h₂ : LocallyOfFiniteType f := hf.2
  exact ⟨⟨inferInstance, inferInstance⟩, h₂⟩

namespace Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Descent along a covering sieve -/

/-- Let `f : X ⟶ Y` be a morphism of presheaves on the big fppf site of `S`, let
`h : yoneda.obj a ⟶ Y` be such that the base change of `f` along `h` is representable, and let `T`
be a covering sieve of `a`. Let `Q` be Zariski local on the target and satisfy fppf descent. If the
base change of `f` along `yoneda.map q ≫ h` has `Q` for every arrow `q` of `T`, then so does the
base change of `f` along `h`. -/
theorem presheaf_of_coveringSieve_of_descendsAlong {Q : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtTarget Q]
    [Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y} {a : BigFppfOver B S hS}
    (h : yoneda.obj a ⟶ Y) (hrep : yoneda.relativelyRepresentable (pullback.snd f h))
    {T : Sieve a} (hTmem : T ∈ BigFppfOver.topology B S hS a)
    (hall : ∀ ⦃b : BigFppfOver B S hS⦄ (q : b ⟶ a), T q →
      (Q.inverseImage (BigFppfOver.toScheme B S hS)).presheaf
        (pullback.snd f (yoneda.map q ≫ h))) :
    (Q.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f h) := by
  refine MorphismProperty.relative_of_snd hrep fun a' k ↦ ?_
  obtain ⟨k', rfl⟩ := yoneda.map_surjective k
  set v : hrep.pullback (yoneda.map k') ⟶ a' := hrep.snd (yoneda.map k')
  refine of_jointlySurjective_flat_locallyOfFinitePresentation (Q := Q)
    ((BigFppfOver.toScheme B S hS).map v) fun x ↦ ?_
  obtain ⟨c, r, hr, hrf, hrp, hx⟩ := BigFppfOver.exists_mem_of_mem_topology B S hS
    ((BigFppfOver.topology B S hS).pullback_stable k' hTmem) x
  have sq1 : IsPullback (hrep.fst (yoneda.map k') ≫ pullback.fst f h) (yoneda.map v) f
      (yoneda.map k' ≫ h) :=
    (hrep.isPullback (yoneda.map k')).paste_horiz (IsPullback.of_hasPullback f h)
  have sq2 : IsPullback (yoneda.map (pullback.fst v r) ≫
        hrep.fst (yoneda.map k') ≫ pullback.fst f h)
      (yoneda.map (pullback.snd v r)) f (yoneda.map (r ≫ k') ≫ h) := by
    rw [Functor.map_comp, Category.assoc]
    exact ((IsPullback.of_hasPullback v r).map yoneda).paste_horiz sq1
  have hq2 := snd_of_isPullback_of_isPullback (IsPullback.of_hasPullback f _) sq2
    (hall (r ≫ k') hr)
  refine ⟨_, (BigFppfOver.toScheme B S hS).map r, _,
    (BigFppfOver.toScheme B S hS).map (pullback.fst v r),
    (BigFppfOver.toScheme B S hS).map (pullback.snd v r),
    (IsPullback.of_hasPullback v r).map (BigFppfOver.toScheme B S hS), hrf, hrp, hx, ?_⟩
  exact MorphismProperty.of_relative_map
    (P := Q.inverseImage (BigFppfOver.toScheme B S hS)) (F := yoneda) hq2

end Space

end AlgebraicGeometry
