/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/ReasonableEtaleCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSite
public import Preliminaries.SitesAndSheaves.UliftYonedaCoproduct
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FiniteCoproduct
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FinitenessConditions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.UniversallyBoundedFibresDescent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.UniversallyBoundedFibresOpenCover
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Glueing.FppfCovering
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject
public import SchemeTheory.ConstructionsOfSchemes.SigmaPoints
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFiniteUniversallyBounded

/-!
# Reasonable algebraic spaces and étale covers with bounded fibres

An algebraic space `X` over a scheme `S` is reasonable if every étale morphism `U ⟶ X` from an
affine scheme has universally bounded fibres. It suffices that there is one jointly surjective
family of étale morphisms from schemes with universally bounded fibres.

## Main results

* `AlgebraicGeometry.Space.exists_boundedEtaleCover_of_isReasonableSpace` and
  `AlgebraicGeometry.Space.isReasonableSpace_of_boundedEtaleCover`: the two implications
* `AlgebraicGeometry.Space.hasUniversallyBoundedFibers_yoneda_map_of_etale`: an étale morphism from
  a quasi-compact scheme to a scheme has universally bounded fibres
* `AlgebraicGeometry.Space.isLocallySurjective_sigmaDesc_yoneda_map_comp`: a locally surjective
  morphism from a scheme stays jointly locally surjective on an open cover of the scheme

## Implementation notes

A family `U_i ⟶ X` is jointly surjective if `∐ U_i ⟶ X` is locally surjective for the fppf topology.

## References

* [Stacks Project, Tag 00WT](https://stacks.math.columbia.edu/tag/00WT)
* [Stacks Project, Tag 03FX](https://stacks.math.columbia.edu/tag/03FX)
* [Stacks Project, Tag 03JA](https://stacks.math.columbia.edu/tag/03JA)
* [Stacks Project, Tag 03JT](https://stacks.math.columbia.edu/tag/03JT)
-/
@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `f : h_U ⟶ X` be locally surjective and `W_i` an open cover of the scheme `U`. Then the
family of the morphisms `h_{W_i} ⟶ X` is jointly locally surjective. -/
theorem isLocallySurjective_sigmaDesc_yoneda_map_comp {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U : BigFppfOver B S hS}
    {I : Type u} (W : I → BigFppfOver B S hS) (j : ∀ i, W i ⟶ U)
    (hopen : ∀ i, _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (j i)))
    (hsurj : ∀ x : (BigFppfOver.toScheme B S hS).obj U, ∃ (i : I)
      (y : (BigFppfOver.toScheme B S hS).obj (W i)),
      (BigFppfOver.toScheme B S hS).map (j i) y = x)
    {f : yoneda.obj U ⟶ X} (hf : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) f) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS)
      (Sigma.desc fun i ↦ yoneda.map (j i) ≫ f) := by
  have := isLocallySurjective_coprodYonedaDesc _ W U j
    (generate_ofArrows_mem_topology_of_openCover B S hS W j hopen hsurj)
  have h : (Sigma.desc fun i ↦ yoneda.map (j i) ≫ f) = coprodYonedaDesc W U j ≫ f :=
    Sigma.hom_ext _ _ fun i ↦ by simp [coprodYonedaDesc]
  rw [h]
  exact Presheaf.isLocallySurjective_comp _ _ _

/-- A reasonable algebraic space has a jointly surjective family of étale morphisms from affine
schemes with universally bounded fibres: (2) implies (1) in [Stacks, Tag 03JT]. -/
@[stacks 03JT "(2) implies (1)"]
theorem exists_boundedEtaleCover_of_isReasonableSpace
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
    (h : IsReasonableSpace B S hS X) :
    ∃ (I : Type u) (U : I → BigFppfOver B S hS) (φ : ∀ i, yoneda.obj (U i) ⟶ X),
      Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc φ) ∧
      ∀ i, IsAffine ((BigFppfOver.toScheme B S hS).obj (U i)) ∧
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) (φ i) ∧
        HasUniversallyBoundedFibers B S hS (U i) (φ i) := by
  obtain ⟨U, f, I, W, j, e, hfS, hfE, hWaff, hje, hjimm, hjetale, -⟩ :=
    IsAlgebraicSpace.exists_affine_coproduct_atlas B S hS X hX
  refine ⟨I, W, fun i ↦ yoneda.map (j i) ≫ f,
    isLocallySurjective_sigmaDesc_yoneda_map_comp B S hS W j hjimm (fun x ↦ ?_)
      (isLocallySurjective_of_surjective_etale B S hS f hfS hfE),
    fun i ↦ ⟨hWaff i, hjetale i, h (W i) (hWaff i) _ (hjetale i)⟩⟩
  obtain ⟨i, y, hy⟩ :=
    exists_sigmaι_eq (fun i ↦ (BigFppfOver.toScheme B S hS).obj (W i)) (e.inv x)
  exact ⟨i, y, by rw [← hje i, Scheme.Hom.comp_apply, hy, Scheme.inv_hom_apply]⟩

/-- An étale morphism of schemes `W ⟶ V` over `S` with `W` quasi-compact has universally bounded
fibres. -/
theorem hasUniversallyBoundedFibers_yoneda_map_of_etale {W V : BigFppfOver B S hS} (f : W ⟶ V)
    [Etale ((BigFppfOver.toScheme B S hS).map f)]
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj W)] :
    HasUniversallyBoundedFibers B S hS W (yoneda.map f) := by
  obtain ⟨_, _⟩ := locallyQuasiFinite_of_etale ((BigFppfOver.toScheme B S hS).map f)
  obtain ⟨N, hN⟩ :=
    hasUniversallyBoundedFibers_of_locallyQuasiFinite ((BigFppfOver.toScheme B S hS).map f)
  exact hasUniversallyBoundedFibers_yoneda_map_of_boundsFiberDegrees B S hS _ N hN

/-- Let `U_i ⟶ X` be a jointly surjective family of étale morphisms with universally bounded fibres
and `ψ : U ⟶ X` an étale morphism from a scheme. Every point of `U` is in the image of an étale
morphism `W ⟶ U` such that the fibres of `W ⟶ X` are universally bounded. -/
private theorem exists_etale_mem_range_hasUniversallyBoundedFibers
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {I : Type u} {Ui : I → BigFppfOver B S hS}
    {φ : ∀ i, yoneda.obj (Ui i) ⟶ X}
    (hloc : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc φ))
    (hetale : ∀ i,
      (MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (φ i))
    (hbnd : ∀ i, HasUniversallyBoundedFibers B S hS (Ui i) (φ i))
    {U : BigFppfOver B S hS} {ψ : yoneda.obj U ⟶ X}
    (hψ : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf ψ) (y : (BigFppfOver.toScheme B S hS).obj U) :
    ∃ (W : BigFppfOver B S hS) (ρ : W ⟶ U), Etale ((BigFppfOver.toScheme B S hS).map ρ) ∧
      y ∈ Set.range ((BigFppfOver.toScheme B S hS).map ρ) ∧
      HasUniversallyBoundedFibers B S hS W (yoneda.map ρ ≫ ψ) := by
  obtain ⟨i, z, hz⟩ := exists_point_factor_of_cover B S hS _ _
    (pullback_family_sieve_cover B S hS ψ Ui φ hloc hψ.rep) y
  obtain ⟨O, hO, hzO, -⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := ⊤) trivial
  have hsq := hψ.rep.isPullback' (φ i)
  let ι := openSiteObjectHom B S hS (hψ.rep.pullback (φ i)) O
  have : Etale ((BigFppfOver.toScheme B S hS).map ι) := inferInstanceAs (Etale O.ι)
  have : Etale ((BigFppfOver.toScheme B S hS).map (hψ.rep.fst' (φ i))) :=
    (hetale i).property ψ _ _ hsq.flip
  have : Etale ((BigFppfOver.toScheme B S hS).map (hψ.rep.snd (φ i))) := hψ.property_snd (φ i)
  refine ⟨_, ι ≫ hψ.rep.fst' (φ i), ?_, ?_, ?_⟩
  · rw [Functor.map_comp]
    infer_instance
  · rw [Functor.map_comp, map_openSiteObjectHom]
    exact ⟨⟨z, hzO⟩, hz⟩
  · have : Etale ((BigFppfOver.toScheme B S hS).map (ι ≫ hψ.rep.snd (φ i))) := by
      rw [Functor.map_comp]
      infer_instance
    have : IsAffine O.toScheme := hO
    have : CompactSpace ((BigFppfOver.toScheme B S hS).obj (openSiteObject B S hS _ O)) :=
      inferInstanceAs (CompactSpace O.toScheme)
    have h := hasUniversallyBoundedFibers_comp B S hS (ι ≫ hψ.rep.snd (φ i)) (φ i)
      (hasUniversallyBoundedFibers_yoneda_map_of_etale B S hS _) (hbnd i)
    rwa [Functor.map_comp, Category.assoc, ← hsq.w, ← Category.assoc, ← Functor.map_comp] at h

/-- Let `W_l ⟶ U` be a finite jointly surjective family of étale morphisms of schemes and
`ψ : U ⟶ X` a morphism to an algebraic space. If the fibres of `W_l ⟶ X` are universally bounded for
every `l`, then so are the fibres of `ψ`. -/
private theorem hasUniversallyBoundedFibers_of_finite_etale_cover
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X) {U : BigFppfOver B S hS}
    {L : Type u} [Finite L] (W : L → BigFppfOver B S hS) (ρ : ∀ l, W l ⟶ U)
    (hρ : ∀ l, Etale ((BigFppfOver.toScheme B S hS).map (ρ l)))
    (hsurj : ∀ y, ∃ l, y ∈ Set.range ((BigFppfOver.toScheme B S hS).map (ρ l)))
    (ψ : yoneda.obj U ⟶ X)
    (hbnd : ∀ l, HasUniversallyBoundedFibers B S hS (W l) (yoneda.map (ρ l) ≫ ψ)) :
    HasUniversallyBoundedFibers B S hS U ψ := by
  let F := BigFppfOver.toScheme B S hS
  let j := BigFppfOver.sigmaIncl B S hS W
  let p : BigFppfOver.sigmaObj B S hS W ⟶ U :=
    Cofan.IsColimit.desc (BigFppfOver.isColimitSigmaCofan B S hS W) ρ
  have hp (l : L) : j l ≫ p = ρ l :=
    Cofan.IsColimit.fac (BigFppfOver.isColimitSigmaCofan B S hS W) ρ l
  have hjopen (l : L) : _root_.AlgebraicGeometry.IsOpenImmersion (F.map (j l)) := by
    rw [BigFppfOver.toScheme_map_sigmaIncl]
    exact inferInstanceAs (_root_.AlgebraicGeometry.IsOpenImmersion
      (Sigma.ι (fun i ↦ F.obj (W i)) l))
  have hjsurj (w : F.obj (BigFppfOver.sigmaObj B S hS W)) : ∃ l z, F.map (j l) z = w := by
    obtain ⟨l, z, hz⟩ := exists_sigmaι_eq (fun l ↦ F.obj (W l)) w
    exact ⟨l, z, by rwa [BigFppfOver.toScheme_map_sigmaIncl]⟩
  have : IsZariskiLocalAtSource @Etale :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  have : Etale (F.map p) := by
    refine IsZariskiLocalAtSource.of_openCover (P := @Etale)
      (Scheme.Cover.mkOfCovers _ _ (fun l ↦ F.map (j l)) hjsurj hjopen) fun l ↦ ?_
    exact (F.map_comp _ _).symm.trans (congrArg F.map (hp l)) ▸ hρ l
  have : Surjective (F.map p) := ⟨fun y ↦ by
    obtain ⟨l, x, hx⟩ := hsurj y
    exact ⟨F.map (j l) x, by rwa [← Scheme.Hom.comp_apply, ← Functor.map_comp, hp]⟩⟩
  refine hasUniversallyBoundedFibers_of_comp_of_surjective_flat B S hS hX p ψ
    (hasUniversallyBoundedFibers_of_finite_openCover B S hS _
      (hX.diagonal_representable.of_diag _) W j hjopen hjsurj fun l ↦ ?_)
  rw [← Category.assoc, ← Functor.map_comp, hp]
  exact hbnd l

/-- An algebraic space with a jointly surjective family of étale morphisms from schemes with
universally bounded fibres is reasonable: (1) implies (2) in [Stacks, Tag 03JT]. -/
@[stacks 03JT "(1) implies (2)"]
theorem isReasonableSpace_of_boundedEtaleCover
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
    {I : Type u} (Ui : I → BigFppfOver B S hS) (φ : ∀ i, yoneda.obj (Ui i) ⟶ X)
    (hloc : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc φ))
    (hetale : ∀ i, (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) (φ i))
    (hbnd : ∀ i, HasUniversallyBoundedFibers B S hS (Ui i) (φ i)) :
    IsReasonableSpace B S hS X := by
  intro U _ ψ hψ
  choose W ρ hρ hmem hbdd using
    exists_etale_mem_range_hasUniversallyBoundedFibers B S hS hloc hetale hbnd hψ
  have hopen y : IsOpen (Set.range ((BigFppfOver.toScheme B S hS).map (ρ y))) :=
    ((BigFppfOver.toScheme B S hS).map (ρ y)).isOpenMap.isOpen_range
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover _ fun y ↦ (hopen y).mem_nhds (hmem y)
  refine hasUniversallyBoundedFibers_of_finite_etale_cover B S hS hX (fun l : t ↦ W l)
    (fun l ↦ ρ l) (fun l ↦ hρ l) (fun y ↦ ?_) ψ fun l ↦ hbdd l
  obtain ⟨l, hl, hy⟩ := Set.mem_iUnion₂.1 (ht.ge (Set.mem_univ y))
  exact ⟨⟨l, hl⟩, hy⟩

end AlgebraicGeometry.Space

end
