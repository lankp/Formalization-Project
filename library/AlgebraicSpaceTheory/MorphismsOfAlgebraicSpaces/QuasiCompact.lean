/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/QuasiCompact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.Descent.Finite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocallyCompactPoints
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparationAxioms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies

/-!
# Quasi-compact morphisms of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.presheaf_quasiCompact_iff_isQuasiCompact`: a representable morphism is
  quasi-compact if and only if its base changes are quasi-compact morphisms of schemes ([Stacks, Tag
  03HD]).
* `AlgebraicGeometry.Space.isQuasiCompact_of_comp_of_isQuasiSeparated`: if `f ≫ g` is quasi-compact
  and `g` is quasi-separated, then `f` is quasi-compact ([Stacks, Tag 03KS]).
* `AlgebraicGeometry.Space.isQuasiCompactSpace_of_isSurjective`,
  `AlgebraicGeometry.Space.isQuasiCompact_of_comp_surjective`: the target of a surjective morphism
  with quasi-compact source is quasi-compact; if `f ≫ q` is quasi-compact and `f` is surjective,
  then `q` is quasi-compact ([Stacks, Tag 040W]).
* `AlgebraicGeometry.Space.isQuasiCompact_tfae`: the equivalent conditions for a morphism to be
  quasi-compact, by base changes to schemes and by étale charts ([Stacks, Tag 03KG]).
* `AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source`,
  `AlgebraicGeometry.Space.isQuasiCompactSpace_pullback`,
  `AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_pullback`: a morphism with quasi-separated
  source is quasi-separated, and fibre products of quasi-compact spaces over a quasi-separated one
  are quasi-compact, those of quasi-separated spaces quasi-separated ([Stacks, Tag 073B]).

## References

* [Stacks Project, Tag 03HD](https://stacks.math.columbia.edu/tag/03HD)
* [Stacks Project, Tag 03KG](https://stacks.math.columbia.edu/tag/03KG)
* [Stacks Project, Tag 03KS](https://stacks.math.columbia.edu/tag/03KS)
* [Stacks Project, Tag 040W](https://stacks.math.columbia.edu/tag/040W)
* [Stacks Project, Tag 073B](https://stacks.math.columbia.edu/tag/073B)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.SeparationLocal

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Every representable base change of a representable quasi-compact morphism is a quasi-compact
morphism of schemes. -/
theorem presheaf_quasiCompact_of_isQuasiCompact {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : F ⟶ G} (hf : yoneda.relativelyRepresentable f) (h : IsQuasiCompact B S hS f) :
    (MorphismProperty.inverseImage (@AlgebraicGeometry.QuasiCompact.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f := by
  have : AlgebraicGeometry.IsZariskiLocalAtTarget (@AlgebraicGeometry.QuasiCompact.{u}) :=
    MorphismProperty.IsLocalAtTarget.of_le Scheme.zariskiPrecoverage_le_fppfPrecoverage
  refine presheaf_of_affine B S hS hf fun a ha k ↦ ?_
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj a) := ha
  exact quasiCompact_of_compactSpace_of_isAffine _ ha
    (compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS
      ((h (yoneda.obj a) (isAlgebraicSpace_yoneda B S hS a)
          (isQuasiCompactSpace_yoneda_obj B S hS inferInstance) k).of_iso B S hS
        ((hf.isPullback k).flip.isoPullback).symm))

/-- **Stacks 03HD.** A representable morphism is quasi-compact exactly when each of its
representable base changes is a quasi-compact morphism of schemes. -/
@[stacks 03HD]
theorem presheaf_quasiCompact_iff_isQuasiCompact {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : F ⟶ G} (hf : yoneda.relativelyRepresentable f) :
    (MorphismProperty.inverseImage (@AlgebraicGeometry.QuasiCompact.{u})
        (BigFppfOver.toScheme B S hS)).presheaf f ↔
      IsQuasiCompact B S hS f :=
  ⟨isQuasiCompact_of_presheaf_quasiCompact B S hS,
    presheaf_quasiCompact_of_isQuasiCompact B S hS hf⟩

/-- The source of a quasi-compact morphism to a quasi-compact algebraic space is quasi-compact. -/
private theorem isQuasiCompactSpace_of_isQuasiCompact_of_isQuasiCompactSpace
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
    (hYqc : IsQuasiCompactSpace B S hS Y) (f : X ⟶ Y) (hf : IsQuasiCompact B S hS f) :
    IsQuasiCompactSpace B S hS X :=
  isQuasiCompactSpace_of_iso B S hS (asIso (pullback.snd (𝟙 Y) f)) (hf Y hY hYqc (𝟙 Y))

/-- **Stacks 03KS.** If `f ≫ g` is quasi-compact and `g` is quasi-separated, then `f` is
quasi-compact. -/
@[stacks 03KS, ega "IV 1.2.4"]
theorem isQuasiCompact_of_comp_of_isQuasiSeparated {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : F ⟶ G) (g : G ⟶ H) (hF : IsAlgebraicSpace B S hS F)
    (hH : IsAlgebraicSpace B S hS H) (hgf : IsQuasiCompact B S hS (f ≫ g))
    (hg : IsQuasiSeparated B S hS g) :
    IsQuasiCompact B S hS f := by
  intro Z hZ hZqc k
  exact isQuasiCompactSpace_of_isQuasiCompact_of_isQuasiCompactSpace B S hS hZ hZqc
    (pullback.mapDesc k f g ≫ pullback.fst (k ≫ g) (f ≫ g)) <|
    isQuasiCompact_comp B S hS
      (isAlgebraicSpace_pullback B S hS (k ≫ g) (f ≫ g) hZ hF hH) hZ _ _
      (isQuasiCompact_mapDesc B S hS k f g hg)
      (isQuasiCompact_of_isPullback B S hS
        (IsPullback.of_hasPullback (k ≫ g) (f ≫ g)).flip hgf)

section Surjective

attribute [local instance] pointTopology

/-- **Stacks 040W, (1).** The target of a surjective morphism with quasi-compact source is
quasi-compact. -/
@[stacks 040W "part (1)"]
theorem isQuasiCompactSpace_of_isSurjective {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G)
    (hf : IsSurjective B S hS f) (hFqc : IsQuasiCompactSpace B S hS F) :
    IsQuasiCompactSpace B S hS G :=
  isQuasiCompactSpace_of_finite_jointly_surjective B S hS (I := PUnit.{1}) (fun _ ↦ hF) hG
    (fun _ ↦ f) ((isJointlySurjective_const_iff B S hS f).mpr hf) fun _ ↦ hFqc

/-- **Stacks 040W, (2).** Let `p = f ≫ q` with `f` surjective. If `p` is quasi-compact, then `q` is
quasi-compact. -/
@[stacks 040W "part (2)"]
theorem isQuasiCompact_of_comp_surjective {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (hH : IsAlgebraicSpace B S hS H) (f : F ⟶ G) (p : F ⟶ H) (q : G ⟶ H) (hcomm : p = f ≫ q)
    (hf : IsSurjective B S hS f) (hp : IsQuasiCompact B S hS p) :
    IsQuasiCompact B S hS q := by
  intro Z hZ hZqc g
  have hbase : IsAlgebraicSpace B S hS (pullback g q) :=
    isAlgebraicSpace_pullback B S hS g q hZ hG hH
  refine isQuasiCompactSpace_of_isSurjective B S hS
    (isAlgebraicSpace_pullback B S hS f (pullback.snd g q) hF hbase hG) hbase
    (pullback.snd f (pullback.snd g q))
    (isSurjective_of_isPullback B S hS
      (AlgebraicSpaces.isPullback_fiberProduct B S hS
        (ObjectProperty.homMk f : (⟨F, hF⟩ : AlgebraicSpaces B S hS) ⟶ ⟨G, hG⟩)
        (ObjectProperty.homMk (pullback.snd g q) :
          (⟨pullback g q, hbase⟩ : AlgebraicSpaces B S hS) ⟶ ⟨G, hG⟩))
      hf)
    (isQuasiCompactSpace_of_iso B S hS
      (pullback.congrHom rfl hcomm ≪≫ (pullbackLeftPullbackSndIso g q f).symm ≪≫
        pullbackSymmetry (pullback.snd g q) f) (hp Z hZ hZqc g))

end Surjective

/-- A morphism is quasi-compact if its base changes along the members of an étale covering of the
target are quasi-compact. -/
theorem isQuasiCompact_of_isEtaleCovering {I : Type u}
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G)
    {Gi : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {g : ∀ i, Gi i ⟶ G}
    (hcov : IsEtaleCovering B S hS Gi g)
    (hlocal : ∀ i, IsQuasiCompact B S hS (pullback.fst (g i) f)) :
    IsQuasiCompact B S hS f := by
  let Y : AlgebraicSpaces B S hS := ⟨G, hG⟩
  let fM : (⟨F, hF⟩ : AlgebraicSpaces B S hS) ⟶ Y := ObjectProperty.homMk f
  let Gi' : I → AlgebraicSpaces B S hS := fun i ↦ ⟨Gi i, hcov.source_isAlgebraicSpace i⟩
  let gM : ∀ i, Gi' i ⟶ Y := fun i ↦ ObjectProperty.homMk (g i)
  have hR : Presieve.ofArrows Gi' gM ∈ Topology.precoverage.{u, u} .fpqc B S hS Y :=
    ⟨I, Gi', gM, rfl, hG, hcov.source_isAlgebraicSpace,
      isFpqcCovering_of_isEtaleCovering B S hS Gi g hcov⟩
  have _ : (quasiCompactProperty B S hS).IsLocalAtTarget
      (Topology.precoverage.{u, u} .fpqc B S hS) := quasiCompact_isLocalAtTarget_fpqc B S hS
  refine MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd
    (P := quasiCompactProperty B S hS)
    (K := Topology.precoverage.{u, u} .fpqc B S hS) (f := fM) hR ?_
  rintro V k _ ⟨i⟩
  exact (quasiCompactMorphismProperty_pullback_snd_iff B S hS fM (gM i)).mpr
    (isQuasiCompact_pullback_snd_of_fst B S hS f (g i) (hlocal i))

/-- **Stacks 03KG, (6) ⟹ (1).** A morphism is quasi-compact if its base changes along the members of
some Zariski covering of the target are quasi-compact. -/
private theorem isQuasiCompact_of_isZariskiCover {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G)
    {I : Type u} {U : I → Subfunctor G} (hU : IsZariskiCover B S hS I U)
    (h : ∀ i, IsQuasiCompact B S hS (pullback.fst (U i).ι f)) :
    IsQuasiCompact B S hS f :=
  isQuasiCompact_of_isEtaleCovering B S hS hF hG f
    (isEtaleCovering_of_isZariskiCovering B S hS hG (fun i ↦ (hU.1 i).1)
      ⟨fun i ↦ (hU.1 i).2, Set.iUnion_eq_univ_iff.mp
        ((isZariskiCover_iff_iUnion_points B S hS G hG I U hU.1).mp hU)⟩) h

/-- **Stacks 03KG.** Equivalent conditions on a morphism `f : F ⟶ G` of algebraic spaces: it is
quasi-compact; its base change along every morphism from a scheme is quasi-compact; the fibre
product with every affine scheme over `G` is quasi-compact; its base change along some surjective
étale morphism from a scheme, or from an algebraic space, is quasi-compact; its base changes along
the members of some Zariski covering of `G` are quasi-compact. -/
@[stacks 03KG]
theorem isQuasiCompact_tfae {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) :
    List.TFAE
      [IsQuasiCompact B S hS f,
        ∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ G),
          IsQuasiCompact B S hS (pullback.fst g f),
        ∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ G),
          IsAffine ((BigFppfOver.toScheme B S hS).obj Z) →
            IsQuasiCompactSpace B S hS (pullback g f),
        ∃ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ G),
          IsSurjective B S hS g ∧ IsEtale B S hS g ∧
            IsQuasiCompact B S hS (pullback.fst g f),
        ∃ (G' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (_ : IsAlgebraicSpace B S hS G')
          (g : G' ⟶ G), IsSurjective B S hS g ∧ IsEtale B S hS g ∧
            IsQuasiCompact B S hS (pullback.fst g f),
        ∃ (I : Type u) (U : I → Subfunctor G) (_ : IsZariskiCover B S hS I U),
          ∀ i, IsQuasiCompact B S hS (pullback.fst (U i).ι f)] := by
  tfae_have 1 → 2 := fun hf Z g ↦
    isQuasiCompact_of_isPullback B S hS (IsPullback.of_hasPullback g f).flip hf
  tfae_have 2 → 3 := fun h Z g haffine ↦
    isQuasiCompactSpace_of_isQuasiCompact_of_isQuasiCompactSpace B S hS
      (isAlgebraicSpace_yoneda B S hS Z) (isQuasiCompactSpace_yoneda_obj B S hS inferInstance)
      _ (h Z g)
  tfae_have 3 → 1 := fun h ↦
    isQuasiCompact_of_isQuasiCompactSpace_pullback_affine B S hS hF hG f fun T hT g ↦ h T g hT
  tfae_have 2 → 4 := fun h ↦ by
    obtain ⟨V, g, hgsurj, hgetale⟩ := hG.exists_atlas
    exact ⟨V, g, (presheafSurjective_iff_isSurjective_yoneda B S hS G hG V g).mp hgsurj,
      isEtale_of_presheaf_etale B S hS hgetale, h V g⟩
  tfae_have 4 → 5 := fun ⟨V, g, hgsurj, hgetale, hqc⟩ ↦
    ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V, g, hgsurj, hgetale, hqc⟩
  tfae_have 5 → 1 := by
    rintro ⟨G', hG', g, hgsurj, hgetale, hqc⟩
    exact isQuasiCompact_of_isEtaleCovering B S hS hF hG f
      (Gi := fun _ : PUnit.{u + 1} ↦ G') (g := fun _ ↦ g)
      ⟨hG, fun _ ↦ hG', fun _ ↦ hgetale,
        (isJointlySurjective_const_iff B S hS g).mpr hgsurj⟩ fun _ ↦ hqc
  tfae_have 1 → 6 := fun hf ↦ ⟨PUnit, fun _ ↦ ⊤, isZariskiCover_top hG, fun _ ↦
    isQuasiCompact_of_isPullback B S hS (IsPullback.of_hasPullback _ f).flip hf⟩
  tfae_have 6 → 1 := fun ⟨_, _, hcover, hlocal⟩ ↦
    isQuasiCompact_of_isZariskiCover B S hS hF hG f hcover hlocal
  tfae_finish


/-- **Stacks 073B, (2).** A morphism with quasi-separated source is quasi-separated. -/
@[stacks 073B "part (2): quasi-separated"]
theorem isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (hFqs : IsAbsolutelyQuasiSeparated B S hS F) (f : F ⟶ G) :
    IsQuasiSeparated B S hS f :=
  isQuasiSeparated_of_isQuasiSeparatedOver B S hS
    (isQuasiSeparatedOver_of_isAbsolutelyQuasiSeparated B S hS hF hFqs) f

/-- **Stacks 073B, (3)**, quasi-compact. A fibre product of quasi-compact algebraic spaces over a
quasi-separated one is quasi-compact. -/
@[stacks 073B "part (3): quasi-compact"]
theorem isQuasiCompactSpace_pullback {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ H)
    (g : G ⟶ H) (hF : IsAlgebraicSpace B S hS F) (hH : IsAlgebraicSpace B S hS H)
    (hFqc : IsQuasiCompactSpace B S hS F) (hGqc : IsQuasiCompactSpace B S hS G)
    (hHqs : IsAbsolutelyQuasiSeparated B S hS H) :
    IsQuasiCompactSpace B S hS (pullback f g) :=
  isQuasiCompact_of_isQuasiCompactSpace B S hS hH hHqs hGqc g F hF hFqc f

/-- **Stacks 073B, (3)**, quasi-separated. A fibre product of quasi-separated algebraic spaces is
quasi-separated. -/
@[stacks 073B "part (3): quasi-separated"]
theorem isAbsolutelyQuasiSeparated_pullback {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : F ⟶ H) (g : G ⟶ H) (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (hH : IsAlgebraicSpace B S hS H)
    (hFqs : IsAbsolutelyQuasiSeparated B S hS F)
    (hGqs : IsAbsolutelyQuasiSeparated B S hS G) :
    IsAbsolutelyQuasiSeparated B S hS (pullback f g) :=
  isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS
    (isAlgebraicSpace_pullback B S hS f g hF hG hH) hGqs
    (isQuasiSeparated_pullback B S hS f g
      (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hF hFqs f))

end AlgebraicGeometry.Space

end
