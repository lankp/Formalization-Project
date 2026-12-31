/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentGrothendieck.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels
public import Preliminaries.ModulesOnSites.Colimits
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact

/-!
# Quasi-coherent modules on a site as an abelian category

The quasi-coherent modules on a ringed site form a Grothendieck abelian category if they are closed
under kernels, cokernels, finite products and filtered colimits, the category of modules is locally
small and they have a separator.

## Main results

* `SheafOfModules.IsQuasicoherentOnSite.of_isZero`: a zero sheaf of modules is quasi-coherent.
* `SheafOfModules.preservesFiniteLimits_ι_isQuasicoherentOnSite`: the inclusion of the
  quasi-coherent modules into all modules is left exact.
* `SheafOfModules.abelianIsQuasicoherentOnSite`,
  `SheafOfModules.isGrothendieckAbelian_fullSubcategory_isQuasicoherentOnSite`: they form an
  abelian, and a Grothendieck abelian, category.
* `AlgebraicGeometry.Space.quasicoherentSheavesAbelianOfClosure`,
  `AlgebraicGeometry.Space.quasicoherentSheaves_isGrothendieckAbelian_of_closure`: the same for the
  small étale ringed site of an algebraic space.

## References

* [Stacks Project, Tag 077V](https://stacks.math.columbia.edu/tag/077V)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 03DB](https://stacks.math.columbia.edu/tag/03DB)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v r m t

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- A section of a zero sheaf of modules is zero. -/
theorem eq_zero_of_isZero {M : SheafOfModules.{m} R} (hM : IsZero M) (X : Cᵒᵖ)
    (x : M.val.obj X) : x = 0 := by
  have h : (𝟙 M : M ⟶ M) = 0 := (IsZero.iff_id_eq_zero M).1 hM
  have h2 := congrArg (fun k : M ⟶ M ↦ k.val.app X x) h
  simpa [show (0 : M ⟶ M).val = 0 from rfl] using h2

/-- The universe lift of a zero sheaf of modules is zero. -/
theorem isZero_uliftForPresentation {M : SheafOfModules.{m} R} (hM : IsZero M) :
    IsZero (uliftForPresentation.{u, v, r, m, t} M) := by
  rw [IsZero.iff_id_eq_zero]
  ext X x
  change x = 0
  exact ULift.ext (eq_zero_of_isZero hM X x.down)

/-- The restriction of a zero sheaf of modules to a slice of the site is zero. -/
theorem isZero_over {M : SheafOfModules.{m} R} (hM : IsZero M) (U : C) :
    IsZero (M.over U) := by
  have : (overFunctor R U).PreservesZeroMorphisms := ⟨fun _ _ ↦ by ext X x; rfl⟩
  exact (overFunctor R U).map_isZero hM

/-- A zero sheaf of modules has a global presentation. -/
theorem hasGlobalPresentation_of_isZero {M : SheafOfModules.{m} R} (hM : IsZero M) :
    M.HasGlobalPresentation := by
  have hP : IsZero (uliftForPresentation.{u, v, r, m, max u v r} M) :=
    isZero_uliftForPresentation hM
  refine ⟨PEmpty.{max u v r m + 1}, PEmpty.{max u v r m + 1},
    uliftForPresentation.{u, v, r, m, max u v r} M,
    uliftForPresentation.{u, v, r, m, max u v r} M,
    fun i ↦ i.elim, fun i ↦ i.elim, ⟨?_⟩, ⟨?_⟩, 0, 0, by rw [zero_comp], ⟨?_⟩⟩
  · exact Cofan.IsColimit.mk _ (fun _ ↦ 0) (fun _ j ↦ j.elim)
      (fun _ k _ ↦ hP.eq_of_src k 0)
  · exact Cofan.IsColimit.mk _ (fun _ ↦ 0) (fun _ j ↦ j.elim)
      (fun _ k _ ↦ hP.eq_of_src k 0)
  · exact Cofork.IsColimit.mk _ (fun _ ↦ 0)
      (fun s ↦ by rw [comp_zero]; exact hP.eq_of_src 0 s.π)
      (fun _ k _ ↦ hP.eq_of_src k 0)

/-- A zero sheaf of modules is quasi-coherent. -/
theorem IsQuasicoherentOnSite.of_isZero {M : SheafOfModules.{m} R} (hM : IsZero M) :
    M.IsQuasicoherentOnSite where
  locally_hasGlobalPresentation U := by
    refine ⟨ULift.{max u v} PUnit, fun _ ↦ U, fun _ ↦ 𝟙 U, ?_,
      fun _ ↦ hasGlobalPresentation_of_isZero (isZero_over hM U)⟩
    have htop : Sieve.ofArrows (fun _ : ULift.{max u v} PUnit ↦ U) (fun _ ↦ 𝟙 U) = ⊤ := by
      refine le_antisymm le_top fun Z g _ ↦ ?_
      rw [Sieve.mem_ofArrows_iff]
      exact ⟨ULift.up PUnit.unit, g, by simp⟩
    rw [htop]
    exact J.top_mem U

/-- The quasi-coherent modules contain a zero object. -/
instance isQuasicoherentOnSite_containsZero [HasZeroObject (SheafOfModules.{m} R)] :
    (isQuasicoherentOnSite.{u, v, r, m} R).ContainsZero where
  exists_zero := by
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := SheafOfModules.{m} R)
    exact ⟨Z, hZ, IsQuasicoherentOnSite.of_isZero hZ⟩

section Reduction

variable (R)
variable [HasWeakSheafify J AddCommGrpCat.{m}] [J.WEqualsLocallyBijective AddCommGrpCat.{m}]
  [(isQuasicoherentOnSite.{u, v, r, m} R).IsClosedUnderKernels]
  [(isQuasicoherentOnSite.{u, v, r, m} R).IsClosedUnderCokernels]
  [(isQuasicoherentOnSite.{u, v, r, m} R).IsClosedUnderFiniteProducts]

/-- The inclusion of the quasi-coherent modules into all modules is left exact if they are closed
under kernels and finite products. -/
theorem preservesFiniteLimits_ι_isQuasicoherentOnSite :
    PreservesFiniteLimits (isQuasicoherentOnSite.{u, v, r, m} R).ι :=
  have : ∀ ⦃X Y : (isQuasicoherentOnSite.{u, v, r, m} R).FullSubcategory⦄ (f : X ⟶ Y),
      PreservesLimit (parallelPair f 0) (isQuasicoherentOnSite.{u, v, r, m} R).ι :=
    fun {_ _} f ↦ ObjectProperty.preservesKernels_ι _ f
  CategoryTheory.Functor.preservesFiniteLimits_of_preservesKernels _

/-- The quasi-coherent modules on a site form an abelian category if they are closed under kernels,
cokernels and finite products. -/
@[instance_reducible] noncomputable def abelianIsQuasicoherentOnSite :
    Abelian (isQuasicoherentOnSite.{u, v, r, m} R).FullSubcategory :=
  inferInstance

/-- The quasi-coherent modules on a site form a Grothendieck abelian category if they are closed
under kernels, cokernels, finite products and filtered colimits, the category of modules is locally
small and they have a separator. -/
theorem isGrothendieckAbelian_fullSubcategory_isQuasicoherentOnSite
    [LocallySmall.{m} (SheafOfModules.{m} R)]
    (hfc : ∀ (K : Type m) [SmallCategory K] [IsFiltered K],
      (isQuasicoherentOnSite.{u, v, r, m} R).IsClosedUnderColimitsOfShape K)
    [HasSeparator (isQuasicoherentOnSite.{u, v, r, m} R).FullSubcategory] :
    IsGrothendieckAbelian.{m} (isQuasicoherentOnSite.{u, v, r, m} R).FullSubcategory := by
  have hsmall : LocallySmall.{m} (isQuasicoherentOnSite.{u, v, r, m} R).FullSubcategory :=
    locallySmall_of_faithful (isQuasicoherentOnSite.{u, v, r, m} R).ι
  have hcolim : HasFilteredColimitsOfSize.{m, m}
      (isQuasicoherentOnSite.{u, v, r, m} R).FullSubcategory :=
    ⟨fun K _ _ ↦ have := hfc K; inferInstance⟩
  have hι := preservesFiniteLimits_ι_isQuasicoherentOnSite R
  have hab5 : AB5OfSize.{m, m} (isQuasicoherentOnSite.{u, v, r, m} R).FullSubcategory :=
    ⟨fun K _ _ ↦ have := hfc K
      HasExactColimitsOfShape.domain_of_functor K
        (isQuasicoherentOnSite.{u, v, r, m} R).ι⟩
  exact ⟨hsmall, hcolim, hab5, inferInstance⟩

end Reduction

end SheafOfModules

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

section Closure

variable [HasWeakSheafify (smallEtaleRingedSite B S hS F hF).J AddCommGrpCat.{m}]
  [((smallEtaleRingedSite B S hS F hF).J).WEqualsLocallyBijective AddCommGrpCat.{m}]
  [(SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
    ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS F hF).O))).IsClosedUnderKernels]
  [(SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
    ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS F hF).O))).IsClosedUnderCokernels]
  [(SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
    ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS F hF).O))).IsClosedUnderFiniteProducts]

/-- The quasi-coherent modules on an algebraic space form an abelian category if they are closed
under kernels, cokernels and finite products. -/
@[instance_reducible] noncomputable def quasicoherentSheavesAbelianOfClosure :
    Abelian (QuasicoherentSheaves.{u, m} B S hS F hF) :=
  SheafOfModules.abelianIsQuasicoherentOnSite _

/-- The quasi-coherent modules on an algebraic space form a Grothendieck abelian category if they
are closed under kernels, cokernels, finite products and filtered colimits, the category of modules
is locally small and they have a separator. -/
theorem quasicoherentSheaves_isGrothendieckAbelian_of_closure
    [LocallySmall.{m} (Modules.{u, m} B S hS F hF)]
    [HasSeparator (QuasicoherentSheaves.{u, m} B S hS F hF)]
    (hfc : ∀ (K : Type m) [SmallCategory K] [IsFiltered K],
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O))).IsClosedUnderColimitsOfShape K) :
    IsGrothendieckAbelian.{m} (QuasicoherentSheaves.{u, m} B S hS F hF) :=
  SheafOfModules.isGrothendieckAbelian_fullSubcategory_isQuasicoherentOnSite _ hfc

end Closure

end AlgebraicGeometry.Space

end
