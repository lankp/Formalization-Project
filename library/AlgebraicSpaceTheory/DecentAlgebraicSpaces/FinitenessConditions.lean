/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/FinitenessConditions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductDecomposition
public import Preliminaries.SitesAndSheaves.Representable.CoproductYonedaRefinement

/-!
# Jointly surjective families over an algebraic space

A family of morphisms `F_i ⟶ G` of presheaves on a site is jointly locally surjective if `∐ F_i ⟶ G`
is locally surjective. The base change of such a family of morphisms from schemes to an algebraic
space is a covering of the big fppf site, and every point of a scheme lifts to a member of a
covering.

## Main results

* `CategoryTheory.Presheaf.isLocallySurjective_sigmaDesc_comp`: compositions of jointly locally
  surjective families
* `CategoryTheory.Presheaf.isIso_of_mono_of_isLocallySurjective`: locally surjective monomorphisms
  of sheaves of sets
* `AlgebraicGeometry.Space.pullback_family_sieve_cover`: the base change of a jointly locally
  surjective family along a representable morphism from a scheme is a covering
* `AlgebraicGeometry.Space.exists_point_factor_of_cover`: every point lifts to a member of a
  covering

## References

* [Stacks Project, Tag 00WT](https://stacks.math.columbia.edu/tag/00WT)
* [Stacks Project, Tag 03JS](https://stacks.math.columbia.edu/tag/03JS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.Presheaf

variable {C : Type v} [Category.{u} C]

/-- A section of a presheaf is locally in the image of a morphism `∐ F_i ⟶ G` if and only if it is
locally in the image of one of the morphisms `F_i ⟶ G`. -/
theorem imageSieve_sigmaDesc_apply_iff {I : Type u} {F : I → Cᵒᵖ ⥤ Type u}
    {G : Cᵒᵖ ⥤ Type u} (f : ∀ i, F i ⟶ G) {A T : C} (x : G.obj (Opposite.op A)) (g : T ⟶ A) :
    Presheaf.imageSieve (Sigma.desc f) x g ↔
      ∃ i, ∃ y : (F i).obj (Opposite.op T), (f i).app _ y = G.map g.op x := by
  have hι (i : I) (y : (F i).obj (Opposite.op T)) :
      (Sigma.desc f).app _ ((Sigma.ι F i).app _ y) = (f i).app _ y := by
    rw [← NatTrans.comp_app_apply, Sigma.ι_comp_desc]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨i, y, hy⟩ ↦ ⟨(Sigma.ι F i).app _ y, (hι i y).trans hy⟩⟩
  obtain ⟨i, z, rfl⟩ := exists_sigmaι_app_eq F _ y
  exact ⟨i, z, (hι i z).symm.trans hy⟩

/-- If a family `F_i ⟶ Y` and, for every `i`, a family `G_ij ⟶ F_i` are jointly locally surjective,
then so is the family of the composites `G_ij ⟶ Y`. -/
theorem isLocallySurjective_sigmaDesc_comp (J : GrothendieckTopology C) {I : Type u}
    {K : I → Type u} {F : I → Cᵒᵖ ⥤ Type u} {G : ∀ i, K i → Cᵒᵖ ⥤ Type u}
    {Y : Cᵒᵖ ⥤ Type u} (f : ∀ i, F i ⟶ Y) (g : ∀ i j, G i j ⟶ F i)
    (hf : Presheaf.IsLocallySurjective J (Sigma.desc f))
    (hg : ∀ i, Presheaf.IsLocallySurjective J (Sigma.desc (g i))) :
    Presheaf.IsLocallySurjective J
      (Sigma.desc fun p : Σ i, K i ↦ g p.1 p.2 ≫ f p.1) := by
  constructor
  intro A x
  apply J.transitive (hf.imageSieve_mem x)
  intro T t ht
  obtain ⟨i, y, hy⟩ := (imageSieve_sigmaDesc_apply_iff f x t).1 ht
  refine J.superset_covering ?_ ((hg i).imageSieve_mem y)
  intro W w hw
  obtain ⟨j, z, hz⟩ := (imageSieve_sigmaDesc_apply_iff (g i) y w).1 hw
  refine (imageSieve_sigmaDesc_apply_iff _ x (w ≫ t)).2 ⟨⟨i, j⟩, z, ?_⟩
  rw [NatTrans.comp_app_apply, hz, NatTrans.naturality_apply, hy, op_comp, Y.map_comp_apply]

/-- A locally surjective monomorphism of sheaves of sets is an isomorphism. -/
theorem isIso_of_mono_of_isLocallySurjective (J : GrothendieckTopology C) {F G : Cᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf J F) (hG : Presheaf.IsSheaf J G) (φ : F ⟶ G) [Mono φ]
    [Presheaf.IsLocallySurjective J φ] : IsIso φ := by
  let ψ : (⟨F, hF⟩ : Sheaf J (Type u)) ⟶ ⟨G, hG⟩ := ⟨φ⟩
  have : IsIso ψ := (Sheaf.isLocallyBijective_iff_isIso ψ).1
    ⟨Presheaf.isLocallyInjective_of_injective J φ fun T ↦ (mono_iff_injective _).1 inferInstance,
      ‹_›⟩
  exact (sheafToPresheaf J (Type u)).map_isIso ψ

end CategoryTheory.Presheaf

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Every point of a scheme lifts to a member of a covering in the big fppf site of `S`. -/
theorem exists_point_factor_of_cover {T : BigFppfOver B S hS} {I : Type u}
    (V : I → BigFppfOver B S hS) (f : ∀ i, V i ⟶ T)
    (hcover : Sieve.ofArrows V f ∈ BigFppfOver.topology B S hS T)
    (y : (BigFppfOver.toScheme B S hS).obj T) :
    ∃ i z, (BigFppfOver.toScheme B S hS).map (f i) z = y := by
  obtain ⟨W, g, hg, z, rfl⟩ := BigFppfOver.exists_mem_arrows_mem_range B S hS hcover y
  obtain ⟨i, k, rfl⟩ := (Sieve.mem_ofArrows_iff V f g).mp hg
  exact ⟨i, (BigFppfOver.toScheme B S hS).map k z, by rw [Functor.map_comp, Scheme.Hom.comp_apply]⟩

/-- The base change of a jointly locally surjective family of morphisms `h_{V i} ⟶ X` along a
representable morphism `h_U ⟶ X` is a covering of `U`. -/
theorem pullback_family_sieve_cover {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U : BigFppfOver B S hS} (a : yoneda.obj U ⟶ X) {I : Type u}
    (V : I → BigFppfOver B S hS) (b : ∀ i, yoneda.obj (V i) ⟶ X)
    (hlocal : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc b))
    (hrep : yoneda.relativelyRepresentable a) :
    Sieve.ofArrows (fun i => hrep.pullback (b i)) (fun i => hrep.fst' (b i)) ∈
      BigFppfOver.topology B S hS U := by
  refine (BigFppfOver.topology B S hS).superset_covering (fun W g hg ↦ ?_)
    (hlocal.imageSieve_mem (yonedaEquiv a))
  obtain ⟨i, y, hy⟩ := (Presheaf.imageSieve_sigmaDesc_apply_iff b _ g).1 hg
  have h : yoneda.map g ≫ a = yoneda.map y ≫ b i := yonedaEquiv.injective (by
    rw [← yonedaEquiv_naturality, yonedaEquiv_comp, yonedaEquiv_yoneda_map, hy])
  exact (Sieve.mem_ofArrows_iff _ _ g).2
    ⟨i, hrep.lift' g _ h, (hrep.lift'_fst g _ h).symm⟩

/-- The étale morphisms of the big fppf site of `S` are stable under base change. -/
instance etale_inverseImage_isStableUnderBaseChange (B : BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) :
    (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).IsStableUnderBaseChange :=
  ⟨fun sq hg ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale.{u})
    (sq.map (BigFppfOver.toScheme B S hS)) hg⟩

end AlgebraicGeometry.Space

end
