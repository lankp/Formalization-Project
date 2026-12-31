/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/ProperCoproduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SitesAndSheaves.Hypercover.ZeroOver

/-!
# Finite coproducts of proper morphisms

For a finite family of proper morphisms of schemes, the induced morphism from the coproduct of the
sources to a common target, and the morphism between the coproducts, are proper.

## Main results

* `AlgebraicGeometry.isProper_sigmaDesc`: a common target.
* `AlgebraicGeometry.universallyClosed_sigmaDesc`: a common target, for universally closed
  morphisms.
* `AlgebraicGeometry.isProper_sigmaMap`: the morphism between the coproducts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe w v u

namespace AlgebraicGeometry

variable {ι : Type v} [Finite ι] {T : Scheme.{u}} {X : ι → Scheme.{u}}

/-- A morphism from a finite coproduct of schemes is closed if its restriction to every summand is
closed. -/
theorem isClosedMap_of_sigma {W : Scheme.{u}} {Z : ι → Scheme.{u}} (k : (∐ Z) ⟶ W)
    (hk : ∀ j, IsClosedMap (Sigma.ι Z j ≫ k).base) : IsClosedMap k.base := by
  intro C hC
  have key : k.base '' C = ⋃ j, (Sigma.ι Z j ≫ k).base '' ((Sigma.ι Z j).base ⁻¹' C) := by
    apply Set.eq_of_subset_of_subset
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨j, x, rfl⟩ : ∃ (j : ι) (x : Z j), (Sigma.ι Z j).base x = y := by
        obtain ⟨x, hx⟩ := (sigmaOpenCover Z).covers y
        exact ⟨_, x, hx⟩
      exact Set.mem_iUnion.2 ⟨j, x, hy, by rw [Scheme.Hom.comp_apply]⟩
    · refine Set.iUnion_subset fun j => ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hx, by rw [← Scheme.Hom.comp_apply]⟩
  rw [key]
  exact isClosed_iUnion_of_finite fun j => hk j _ (hC.preimage (Sigma.ι Z j).continuous)

/-- For a finite family of universally closed morphisms with a common target, the morphism from the
coproduct is universally closed. -/
theorem universallyClosed_sigmaDesc (g : ∀ j, X j ⟶ T) [∀ j, UniversallyClosed (g j)] :
    UniversallyClosed (Sigma.desc g) := by
  rw [universallyClosed_eq]
  intro X' Y' i₁ i₂ f' H
  set P : ι → Scheme.{u} := fun j => pullback i₂ (g j)
  have key := IsUniversalColimit.isPullback_of_isColimit_left
    (FinitaryPreExtensive.isUniversal_finiteCoproducts (coproductIsCoproduct X))
    g (Sigma.desc g) i₂ (fun j => pullback.fst i₂ (g j)) (fun j => pullback.snd i₂ (g j))
    (fun j => IsPullback.of_hasPullback _ _) (coproductIsCoproduct P)
  set k := Cofan.IsColimit.desc (coproductIsCoproduct P) (fun j => pullback.fst i₂ (g j))
  let e := key.isoIsPullback _ _ H
  have he : e.hom ≫ f' = k := by simp [e, k]
  refine IsClosedMap.of_comp_surjective (Scheme.homeoOfIso e).surjective
    (Scheme.Hom.continuous _) ?_
  change IsClosedMap (e.hom ≫ f').base
  rw [he]
  refine isClosedMap_of_sigma _ fun j => ?_
  rw [show Sigma.ι P j ≫ k = pullback.fst i₂ (g j) from Cofan.IsColimit.fac _ _ _]
  exact Scheme.Hom.isClosedMap _

/-- For a family of morphisms locally of finite type with a common target, the morphism from the
coproduct is locally of finite type. -/
theorem locallyOfFiniteType_sigmaDesc {ι : Type v} [Small.{u} ι] {X : ι → Scheme.{u}}
    (g : ∀ j, X j ⟶ T) [∀ j, LocallyOfFiniteType (g j)] :
    LocallyOfFiniteType (Sigma.desc g) :=
  HasRingHomProperty.instIsZariskiLocalAtSource.sigmaDesc fun _ => inferInstance

/-- The preimage of an open `U` under the codiagonal `∐ T ⟶ T` is the union of the copies of `U`. -/
theorem preimage_sigmaDesc_id (T : Scheme.{u}) (U : T.Opens) :
    (Sigma.desc (fun _ : ι => 𝟙 T)) ⁻¹ᵁ U = ⨆ j : ι, (Sigma.ι (fun _ : ι => T) j) ''ᵁ U := by
  have key : ∀ j : ι, (Sigma.ι (fun _ : ι => T) j) ''ᵁ U
      = (Sigma.ι (fun _ : ι => T) j).opensRange ⊓ (Sigma.desc (fun _ : ι => 𝟙 T)) ⁻¹ᵁ U := by
    intro j
    rw [← Scheme.Hom.image_preimage_eq_opensRange_inf]
    congr 1
    rw [← Scheme.Hom.comp_preimage, Sigma.ι_comp_desc]
    simp
  have hcov : ⨆ j : ι, (Sigma.ι (fun _ : ι => T) j).opensRange = ⊤ :=
    (sigmaOpenCover (fun _ : ι => T)).iSup_opensRange
  calc (Sigma.desc (fun _ : ι => 𝟙 T)) ⁻¹ᵁ U
      = (⨆ j : ι, (Sigma.ι (fun _ : ι => T) j).opensRange) ⊓
          (Sigma.desc (fun _ : ι => 𝟙 T)) ⁻¹ᵁ U := by rw [hcov, top_inf_eq]
    _ = ⨆ j : ι, (Sigma.ι (fun _ : ι => T) j) ''ᵁ U := by
        rw [iSup_inf_eq]
        exact iSup_congr fun j => (key j).symm

/-- The codiagonal `∐ T ⟶ T` of a finite family of copies of `T` is affine. -/
theorem isAffineHom_sigmaDesc_id (T : Scheme.{u}) :
    IsAffineHom (Sigma.desc (fun _ : ι => 𝟙 T)) := by
  refine ⟨fun U hU => ?_⟩
  rw [preimage_sigmaDesc_id]
  have hsub : ∀ j : ι, (Sigma.ι (fun _ : ι => T) j) ''ᵁ U
      ≤ (Sigma.ι (fun _ : ι => T) j).opensRange := by
    rintro j _ ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  exact IsAffineOpen.iSup_of_disjoint (fun j => hU.image_of_isOpenImmersion _)
    fun j l hjl => (disjoint_opensRange_sigmaι (fun _ : ι => T) j l hjl).mono (hsub j) (hsub l)

/-- Each member of a finite family of morphisms is the base change of the morphism of coproducts
along the inclusion of its target. -/
theorem isPullback_sigmaMap {Y : ι → Scheme.{u}} (g : ∀ j, X j ⟶ Y j) (j : ι) :
    IsPullback (Sigma.ι X j) (g j) (Limits.Sigma.map g) (Sigma.ι Y j) := by
  have hvk := FinitaryExtensive.isVanKampen_finiteCoproducts (coproductIsCoproduct Y)
  have h2 := hvk (Cofan.mk (∐ X) (Sigma.ι X)) (Discrete.natTrans fun l => g l.as)
    (Limits.Sigma.map g) ?_ (NatTrans.Equifibered.of_discrete _)
  · exact h2.mp ⟨coproductIsCoproduct X⟩ ⟨j⟩
  · ext l
    obtain ⟨l⟩ := l
    simp

/-- The morphism of coproducts `∐ X ⟶ ∐ Y` of a finite family of proper morphisms is proper. -/
theorem isProper_sigmaMap {Y : ι → Scheme.{u}} (g : ∀ j, X j ⟶ Y j) [∀ j, IsProper (g j)] :
    IsProper (Limits.Sigma.map g) := by
  have hg : ∀ j, IsProper (g j) := fun j => inferInstance
  refine IsZariskiLocalAtTarget.of_openCover (P := @IsProper) (sigmaOpenCover Y) fun j => ?_
  change IsProper (pullback.snd (Limits.Sigma.map g) (Sigma.ι Y j))
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsProper
      (isPullback_sigmaMap g j).isoPullback.hom,
    (isPullback_sigmaMap g j).isoPullback_hom_snd]
  exact hg j

/-- The morphism `Sigma.desc g` is the morphism of coproducts followed by the codiagonal. -/
theorem sigmaDesc_eq_sigmaMap_comp (g : ∀ j, X j ⟶ T) :
    Sigma.desc g = Limits.Sigma.map g ≫ Sigma.desc (fun _ : ι => 𝟙 T) := by
  ext j
  simp

/-- For a finite family of proper morphisms with a common target, the morphism from the coproduct is
proper. -/
theorem isProper_sigmaDesc (g : ∀ j, X j ⟶ T) [∀ j, IsProper (g j)] :
    IsProper (Sigma.desc g) := by
  have h₁ : UniversallyClosed (Sigma.desc g) := universallyClosed_sigmaDesc g
  have h₂ : LocallyOfFiniteType (Sigma.desc g) := locallyOfFiniteType_sigmaDesc g
  have h₃ : IsSeparated (Sigma.desc g) := by
    rw [sigmaDesc_eq_sigmaMap_comp g]
    have := isProper_sigmaMap g
    have := isAffineHom_sigmaDesc_id (ι := ι) T
    infer_instance
  exact ⟨⟩

end AlgebraicGeometry

end
