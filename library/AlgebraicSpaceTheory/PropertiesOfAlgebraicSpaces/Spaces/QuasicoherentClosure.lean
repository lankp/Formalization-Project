/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentClosure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentGrothendieck
public import SchemeTheory.Descent.SectionUniverseLiftColimits
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finite products of quasi-coherent modules on a site

The quasi-coherent modules on a ringed site are closed under finite products if global presentations
restrict along the morphisms of the site.

## Main results

* `CategoryTheory.Limits.isColimitCokernelCoforkBiprodMap`: the biproduct of two cokernel coforks is
  a cokernel cofork.
* `SheafOfModules.HasGlobalPresentation.biprod`: the biproduct of two modules with global
  presentations has a global presentation.
* `SheafOfModules.IsQuasicoherentOnSite.biprod`,
  `SheafOfModules.isClosedUnderFiniteProducts_isQuasicoherentOnSite`: closure under biproducts and
  finite products.

## References

* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 0GNB](https://stacks.math.columbia.edu/tag/0GNB)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v r m t

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

variable {R : Sheaf J RingCat.{r}}

/-- The universe lift of sheaves of modules preserves finite limits. -/
instance uliftForPresentationFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (uliftForPresentationFunctor.{u, v, r, m, t} (R := R)) := by
  let G := SheafOfModules.forget.{max t m} R ⋙ PresheafOfModules.toPresheaf R.obj
  have hG : PreservesFiniteLimits
      (uliftForPresentationFunctor.{u, v, r, m, t} (R := R) ⋙ G) := by
    change PreservesFiniteLimits
      ((SheafOfModules.forget.{m} R ⋙ PresheafOfModules.toPresheaf R.obj) ⋙
        (Functor.whiskeringRight Cᵒᵖ AddCommGrpCat.{m} AddCommGrpCat.{max t m}).obj
          AddCommGrpCat.uliftFunctor.{t, m})
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves
    (uliftForPresentationFunctor.{u, v, r, m, t} (R := R)) G

end SheafOfModules

namespace CategoryTheory.Limits

variable {D : Type u} [Category.{v} D] [Preadditive D]

/-- The biproduct of two pairs of morphisms with zero composite has zero composite. -/
theorem biprod_map_comp_biprod_map_eq_zero {Q₁ P₁ N₁ Q₂ P₂ N₂ : D}
    [HasBinaryBiproduct Q₁ Q₂] [HasBinaryBiproduct P₁ P₂] [HasBinaryBiproduct N₁ N₂]
    {a₁ : Q₁ ⟶ P₁} {b₁ : P₁ ⟶ N₁} {a₂ : Q₂ ⟶ P₂} {b₂ : P₂ ⟶ N₂}
    (h₁ : a₁ ≫ b₁ = 0) (h₂ : a₂ ≫ b₂ = 0) :
    biprod.map a₁ a₂ ≫ biprod.map b₁ b₂ = 0 := by
  refine biprod.hom_ext' _ _ ?_ ?_
  · rw [comp_zero, biprod.inl_map_assoc, biprod.inl_map, ← Category.assoc, h₁, zero_comp]
  · rw [comp_zero, biprod.inr_map_assoc, biprod.inr_map, ← Category.assoc, h₂, zero_comp]

/-- The biproduct of two cokernel coforks is a cokernel cofork. -/
noncomputable def isColimitCokernelCoforkBiprodMap {Q₁ P₁ N₁ Q₂ P₂ N₂ : D}
    [HasBinaryBiproduct Q₁ Q₂] [HasBinaryBiproduct P₁ P₂] [HasBinaryBiproduct N₁ N₂]
    {a₁ : Q₁ ⟶ P₁} {b₁ : P₁ ⟶ N₁} {a₂ : Q₂ ⟶ P₂} {b₂ : P₂ ⟶ N₂}
    (h₁ : a₁ ≫ b₁ = 0) (hb₁ : IsColimit (CokernelCofork.ofπ b₁ h₁))
    (h₂ : a₂ ≫ b₂ = 0) (hb₂ : IsColimit (CokernelCofork.ofπ b₂ h₂)) :
    IsColimit (CokernelCofork.ofπ (biprod.map b₁ b₂)
      (biprod_map_comp_biprod_map_eq_zero h₁ h₂)) := by
  have he₁ : Epi b₁ := Cofork.IsColimit.epi hb₁
  have he₂ : Epi b₂ := Cofork.IsColimit.epi hb₂
  refine CokernelCofork.IsColimit.ofπ' _ _ fun {A} k hk ↦ ?_
  have hk₁ : a₁ ≫ biprod.inl ≫ k = 0 := by
    have h := biprod.inl ≫= hk
    rwa [comp_zero, biprod.inl_map_assoc] at h
  have hk₂ : a₂ ≫ biprod.inr ≫ k = 0 := by
    have h := biprod.inr ≫= hk
    rwa [comp_zero, biprod.inr_map_assoc] at h
  obtain ⟨l₁, hl₁⟩ := CokernelCofork.IsColimit.desc' hb₁ _ hk₁
  obtain ⟨l₂, hl₂⟩ := CokernelCofork.IsColimit.desc' hb₂ _ hk₂
  refine ⟨biprod.desc l₁ l₂, biprod.hom_ext' _ _ ?_ ?_⟩
  · rw [biprod.inl_map_assoc, biprod.inl_desc]
    exact hl₁
  · rw [biprod.inr_map_assoc, biprod.inr_desc]
    exact hl₂

end CategoryTheory.Limits

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

private instance : HasBinaryBiproducts (SheafOfModules.{m} R) :=
  HasBinaryBiproducts.of_hasBinaryProducts

/-- A functor preserving finite limits between preadditive categories preserves binary biproducts.
-/
private noncomputable def mapBiprodOfPreservesFiniteLimits {D E : Type*} [Category D] [Category E]
    [Preadditive D] [Preadditive E] [HasBinaryBiproducts E] (F : D ⥤ E) [PreservesFiniteLimits F]
    [F.PreservesZeroMorphisms] (M N : D) [HasBinaryBiproduct M N] :
    F.obj (M ⊞ N) ≅ F.obj M ⊞ F.obj N :=
  have := preservesBinaryBiproducts_of_preservesBinaryProducts F
  F.mapBiprod M N

/-- The biproduct of two sheaves of modules with global presentations has a global presentation. -/
theorem HasGlobalPresentation.biprod {M N : SheafOfModules.{m} R} [HasBinaryBiproduct M N]
    (hM : M.HasGlobalPresentation) (hN : N.HasGlobalPresentation) :
    (M ⊞ N).HasGlobalPresentation := by
  obtain ⟨I₁, K₁, P₁, Q₁, ι₁, κ₁, ⟨hP₁⟩, ⟨hQ₁⟩, a₁, b₁, hab₁, ⟨hb₁⟩⟩ := hM
  obtain ⟨I₂, K₂, P₂, Q₂, ι₂, κ₂, ⟨hP₂⟩, ⟨hQ₂⟩, a₂, b₂, hab₂, ⟨hb₂⟩⟩ := hN
  let e : uliftForPresentation.{u, v, r, m, max u v r} (M ⊞ N) ≅
      uliftForPresentation.{u, v, r, m, max u v r} M ⊞
        uliftForPresentation.{u, v, r, m, max u v r} N :=
    mapBiprodOfPreservesFiniteLimits (uliftForPresentationFunctor.{u, v, r, m, max u v r} (R := R))
      M N
  refine ⟨I₁ ⊕ I₂, K₁ ⊕ K₂, P₁ ⊞ P₂, Q₁ ⊞ Q₂,
    Sum.elim (fun i ↦ ι₁ i ≫ biprod.inl) (fun i ↦ ι₂ i ≫ biprod.inr),
    Sum.elim (fun i ↦ κ₁ i ≫ biprod.inl) (fun i ↦ κ₂ i ≫ biprod.inr),
    ⟨?_⟩, ⟨?_⟩, biprod.map a₁ a₂, biprod.map b₁ b₂ ≫ e.inv, ?_, ⟨?_⟩⟩
  · exact isColimitCofanSumOfBinaryCofan hP₁ hP₂ (BinaryBiproduct.isColimit P₁ P₂)
  · exact isColimitCofanSumOfBinaryCofan hQ₁ hQ₂ (BinaryBiproduct.isColimit Q₁ Q₂)
  · rw [← Category.assoc, biprod_map_comp_biprod_map_eq_zero hab₁ hab₂, zero_comp]
  · exact (isColimitCokernelCoforkBiprodMap hab₁ hb₁ hab₂ hb₂).ofIsoColimit
      (Cofork.ext e.symm rfl)

/-- Restriction to a slice of the site preserves finite limits. -/
theorem preservesFiniteLimits_overFunctor (R : Sheaf J RingCat.{r}) (X : C) :
    PreservesFiniteLimits (overFunctor.{m} R X) :=
  preservesFiniteLimits_pushforward _

/-- The restriction of a biproduct to a slice of the site has a global presentation if those of the
two modules have. -/
theorem HasGlobalPresentation.over_biprod {M N : SheafOfModules.{m} R}
    [HasBinaryBiproduct M N] (X : C)
    (hM : (M.over X).HasGlobalPresentation) (hN : (N.over X).HasGlobalPresentation) :
    ((M ⊞ N).over X).HasGlobalPresentation := by
  have : PreservesFiniteLimits (overFunctor.{m} R X) := preservesFiniteLimits_overFunctor R X
  have : (overFunctor.{m} R X).PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  exact HasGlobalPresentation.of_iso
    (mapBiprodOfPreservesFiniteLimits (overFunctor.{m} R X) M N).symm
    (HasGlobalPresentation.biprod.{max u v, v, r, m} hM hN)

/-- The biproduct of two quasi-coherent modules is quasi-coherent, if global presentations restrict
along the morphisms of the site. -/
theorem IsQuasicoherentOnSite.biprod
    (hres : ∀ (M : SheafOfModules.{m} R) {X Y : C}, (X ⟶ Y) →
      (M.over Y).HasGlobalPresentation → (M.over X).HasGlobalPresentation)
    {M N : SheafOfModules.{m} R} [HasBinaryBiproduct M N]
    (hM : M.IsQuasicoherentOnSite) (hN : N.IsQuasicoherentOnSite) :
    (M ⊞ N).IsQuasicoherentOnSite where
  locally_hasGlobalPresentation U := by
    classical
    obtain ⟨I, V, f, hV, hPV⟩ := hM.locally_hasGlobalPresentation U
    obtain ⟨I', V', f', hV', hPV'⟩ := hN.locally_hasGlobalPresentation U
    set S : Sieve U := Sieve.ofArrows V f ⊓ Sieve.ofArrows V' f' with hSdef
    have hS : S ∈ J U := J.intersection_covering hV hV'
    refine ⟨{g : Over U // S g.hom}, fun a ↦ a.1.left, fun a ↦ a.1.hom, ?_, ?_⟩
    · have hEq : Sieve.ofArrows (fun a : {g : Over U // S g.hom} ↦ a.1.left)
          (fun a ↦ a.1.hom) = S := by
        refine le_antisymm (fun Z g hg ↦ ?_) (fun Z g hg ↦ ?_)
        · obtain ⟨a, b, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hg
          exact S.downward_closed a.2 b
        · rw [Sieve.mem_ofArrows_iff]
          exact ⟨⟨Over.mk g, hg⟩, 𝟙 Z, by simp⟩
      rw [hEq]
      exact hS
    · intro a
      obtain ⟨i, c, hc⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp a.2.1
      obtain ⟨i', c', hc'⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp a.2.2
      exact HasGlobalPresentation.over_biprod _ (hres M c (hPV i)) (hres N c' (hPV' i'))

section Closure

variable (R) in
/-- The quasi-coherent modules on a site are closed under binary products, if global presentations
restrict along the morphisms of the site. -/
theorem isClosedUnderBinaryProducts_isQuasicoherentOnSite
    (hres : ∀ (M : SheafOfModules.{m} R) {X Y : C}, (X ⟶ Y) →
      (M.over Y).HasGlobalPresentation → (M.over X).HasGlobalPresentation) :
    (isQuasicoherentOnSite.{u, v, r, m} R).IsClosedUnderBinaryProducts :=
  ObjectProperty.IsClosedUnderLimitsOfShape.mk' (by
    rintro _ ⟨G, hG⟩
    have : HasBinaryBiproduct (G.obj ⟨WalkingPair.left⟩) (G.obj ⟨WalkingPair.right⟩) :=
      HasBinaryBiproduct.of_hasBinaryProduct _ _
    refine ObjectProperty.prop_of_iso _
      ((HasLimit.isoOfNatIso (diagramIsoPair G)).trans (IsLimit.conePointUniqueUpToIso
        (limit.isLimit (pair _ _)) (BinaryBiproduct.isLimit _ _))).symm ?_
    exact IsQuasicoherentOnSite.biprod hres (hG ⟨WalkingPair.left⟩) (hG ⟨WalkingPair.right⟩))

variable (R) in
/-- The quasi-coherent modules on a site are closed under binary coproducts, if global presentations
restrict along the morphisms of the site. -/
theorem isClosedUnderBinaryCoproducts_isQuasicoherentOnSite
    (hres : ∀ (M : SheafOfModules.{m} R) {X Y : C}, (X ⟶ Y) →
      (M.over Y).HasGlobalPresentation → (M.over X).HasGlobalPresentation) :
    (isQuasicoherentOnSite.{u, v, r, m} R).IsClosedUnderBinaryCoproducts :=
  ObjectProperty.IsClosedUnderColimitsOfShape.mk' (by
    rintro _ ⟨G, hG⟩
    have : HasBinaryBiproduct (G.obj ⟨WalkingPair.left⟩) (G.obj ⟨WalkingPair.right⟩) :=
      HasBinaryBiproduct.of_hasBinaryProduct _ _
    refine ObjectProperty.prop_of_iso _
      ((HasColimit.isoOfNatIso (diagramIsoPair G)).trans
        (IsColimit.coconePointUniqueUpToIso (colimit.isColimit (pair _ _))
          (BinaryBiproduct.isColimit _ _))).symm ?_
    exact IsQuasicoherentOnSite.biprod hres (hG ⟨WalkingPair.left⟩) (hG ⟨WalkingPair.right⟩))

variable (R) in
/-- The quasi-coherent modules on a site are closed under finite products, if global presentations
restrict along the morphisms of the site. -/
theorem isClosedUnderFiniteProducts_isQuasicoherentOnSite
    (hres : ∀ (M : SheafOfModules.{m} R) {X Y : C}, (X ⟶ Y) →
      (M.over Y).HasGlobalPresentation → (M.over X).HasGlobalPresentation) :
    (isQuasicoherentOnSite.{u, v, r, m} R).IsClosedUnderFiniteProducts := by
  have : HasZeroObject (SheafOfModules.{m} R) := hasZeroObject_of_hasTerminal_object
  have := isClosedUnderBinaryProducts_isQuasicoherentOnSite R hres
  exact ObjectProperty.IsClosedUnderFiniteProducts.mk'

end Closure

end SheafOfModules

end
