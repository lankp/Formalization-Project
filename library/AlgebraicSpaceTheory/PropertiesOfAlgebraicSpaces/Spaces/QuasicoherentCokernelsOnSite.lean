/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentCokernelsOnSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsCokernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ShortExactQuasicoherent

/-!
# Quasi-coherence of a cokernel on an algebraic space

## Main results

* `SheafOfModules.IsQuasicoherentOnSite.of_hasGlobalPresentation_pair_of_coverDense`: a module `T`
  is quasi-coherent if, on the image of a cover-dense functor, it has a global presentation where
  `M` and `N` have.
* `SheafOfModules.val_app_factorThruImage`: the factorization of a morphism through its image, on
  sections.
* `SheafOfModules.exact_val_app_cokernel_π`: the sections of a cokernel sequence are exact if the
  morphism to the image is surjective on sections.
* `AlgebraicGeometry.Space.hasCokernel_modules`: morphisms of modules have cokernels.
* `AlgebraicGeometry.Space.coverByImage_affineEtaleInclusion_mem`: the affine étale charts cover
  every étale chart.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_cokernel_of_isCartesian`: the cokernel of a
  morphism of cartesian modules is quasi-coherent if the morphisms to the image and to the cokernel
  are surjective on the sections over affine charts.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v r m

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- A module `T` is quasi-coherent if, on the image of a cover-dense functor, it has a global
presentation where `M` and `N` have. -/
theorem IsQuasicoherentOnSite.of_hasGlobalPresentation_pair_of_coverDense
    {D : Type u} [Category.{v} D] (G : D ⥤ C)
    (hG : ∀ U : C, Sieve.coverByImage G U ∈ J U)
    {M N T : SheafOfModules.{m} R}
    (hM : M.IsQuasicoherentOnSite) (hN : N.IsQuasicoherentOnSite)
    (h : ∀ W : D, (M.over (G.obj W)).HasGlobalPresentation →
      (N.over (G.obj W)).HasGlobalPresentation →
        (T.over (G.obj W)).HasGlobalPresentation) :
    T.IsQuasicoherentOnSite where
  locally_hasGlobalPresentation U := by
    obtain ⟨I₁, V₁, p₁, hc₁, hM'⟩ := hM.locally_hasGlobalPresentation U
    obtain ⟨I₂, V₂, p₂, hc₂, hN'⟩ := hN.locally_hasGlobalPresentation U
    set S : Sieve U := Sieve.ofArrows V₁ p₁ ⊓ Sieve.ofArrows V₂ p₂
    have hS : S ∈ J U := J.intersection_covering hc₁ hc₂
    have hpres : ∀ {Z : C} (g : Z ⟶ U), S.arrows g →
        (M.over Z).HasGlobalPresentation ∧ (N.over Z).HasGlobalPresentation := by
      intro Z g hg
      obtain ⟨j₁, a₁, -⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hg.1
      obtain ⟨j₂, a₂, -⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hg.2
      exact ⟨DCAG.SheafOfModules.hasGlobalPresentation_overMap M a₁ (hM' j₁),
        DCAG.SheafOfModules.hasGlobalPresentation_overMap N a₂ (hN' j₂)⟩
    refine ⟨Σ W : D, {g : G.obj W ⟶ U // S.arrows g}, fun i ↦ G.obj i.1, fun i ↦ i.2.1,
      ?_, fun i ↦ h i.1 (hpres i.2.1 i.2.2).1 (hpres i.2.1 i.2.2).2⟩
    refine J.transitive hS _ fun {Z} {g} hg ↦ J.superset_covering ?_ (hG Z)
    rintro Y k ⟨⟨W, l, n, hfac⟩⟩
    rw [Sieve.pullback_apply, Sieve.mem_ofArrows_iff]
    exact ⟨⟨W, ⟨n ≫ g, S.downward_closed hg n⟩⟩, l, by rw [← Category.assoc, hfac]⟩

/-! ### Sections of a morphism and of the projection to its cokernel -/

/-- The factorization of a morphism through its image, on sections. -/
theorem val_app_factorThruImage {M N : SheafOfModules.{m} R} (f : M ⟶ N)
    [HasCokernel f] [HasKernel (cokernel.π f)] (X : Cᵒᵖ) (x : M.val.obj X) :
    (kernel.ι (cokernel.π f)).val.app X ((Abelian.factorThruImage f).val.app X x)
      = f.val.app X x :=
  ConcreteCategory.congr_hom
    (congrArg (fun φ ↦ (SheafOfModules.Hom.val φ).app X) (Abelian.image.fac f)) x

/-- The sections of a cokernel sequence are exact if the morphism to the image is surjective on
sections. -/
theorem exact_val_app_cokernel_π {M N : SheafOfModules.{m} R} (f : M ⟶ N)
    [HasCokernel f] [HasKernel (cokernel.π f)] (X : Cᵒᵖ)
    (hs : Function.Surjective ((Abelian.factorThruImage f).val.app X)) :
    Function.Exact (f.val.app X) ((cokernel.π f).val.app X) := by
  have h0 : Function.Exact ((kernel.ι (cokernel.π f)).val.app X)
      ((cokernel.π f).val.app X) :=
    exact_val_app_of_isKernelIso (Iso.refl _) (Category.id_comp _) X
  intro y
  refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨z, hz⟩ := (h0 y).mp hy
    obtain ⟨x, hx⟩ := hs z
    exact ⟨x, by rw [← val_app_factorThruImage f X x, hx, hz]⟩
  · rintro ⟨x, rfl⟩
    exact (h0 _).mpr ⟨(Abelian.factorThruImage f).val.app X x,
      val_app_factorThruImage f X x⟩

end SheafOfModules

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- Morphisms of sheaves of modules on the small étale site of an algebraic space have cokernels. -/
instance hasCokernel_modules {M N : Modules.{u, u} B S hS F hF} (f : M ⟶ N) : HasCokernel f :=
  inferInstance

/-- The affine étale charts cover every étale chart. -/
theorem coverByImage_affineEtaleInclusion_mem (U : (smallEtaleRingedSite B S hS F hF).C) :
    Sieve.coverByImage (AffineEtale.inclusion B S hS F) U ∈
      (smallEtaleRingedSite B S hS F hF).J U :=
  ((AffineEtale.inclusion_isSpecialCocontinuous B S hS F hF).2.isCoverDense').is_cover U

/-- The cokernel of a morphism of cartesian modules is quasi-coherent if the morphisms to the image
and to the cokernel are surjective on the sections over affine charts. -/
theorem isQuasicoherentOnSite_cokernel_of_isCartesian {M N : Modules.{u, u} B S hS F hF}
    (f : M ⟶ N) (hM : IsCartesianOnAffineCharts M) (hN : IsCartesianOnAffineCharts N)
    (hpi : ∀ U : SmallEtale B S hS F,
      IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U) →
        Function.Surjective ((cokernel.π f).val.app (Opposite.op U)))
    (him : ∀ U : SmallEtale B S hS F,
      IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U) →
        Function.Surjective ((Abelian.factorThruImage f).val.app (Opposite.op U))) :
    (cokernel f).IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_of_isCartesianOnAffineCharts _
    (isCartesianOnAffineCharts_cokernel f (cokernel.π f) hpi
      (fun U hU ↦ SheafOfModules.exact_val_app_cokernel_π f (Opposite.op U) (him U hU)) hM hN)

end AlgebraicGeometry.Space

end
