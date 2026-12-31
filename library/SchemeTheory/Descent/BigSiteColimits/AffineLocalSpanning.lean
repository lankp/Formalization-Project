/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineLocalSpanning.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Mathlib.CategoryTheory.Sites.EpiMono
public import SchemeTheory.Descent.BigSiteColimits.H1Vanishing
public import SchemeTheory.Descent.BigSiteColimits.CechAmitsur
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Sites.Precoverage.Generates
public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import Preliminaries.CommutativeAlgebra.Descent.AmitsurComplex
public import Preliminaries.CommutativeAlgebra.Etale.Lifting
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardRightExact
public import Preliminaries.SitesAndSheaves.WeaklyContractible
public import SchemeTheory.Descent.BigSiteColimits.AffineQuasiCompact
public import SchemeTheory.Descent.BigSiteColimits.SheafBaseChange
public import SchemeTheory.TopologiesOnSchemes.Etale.BigSiteCoverings
public import SchemeTheory.TopologiesOnSchemes.Etale.SiteAxioms
public import SchemeTheory.TopologiesOnSchemes.Fppf.SieveToFamily
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSiteCoverings
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSiteOver
public import SchemeTheory.TopologiesOnSchemes.Syntomic.BigSiteOver
public import SchemeTheory.TopologiesOnSchemes.SyntomicTopology.SiteRefinement
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import SchemeTheory.Descent.BigSiteColimits.AffineDescent

/-!
# Sections spanned by global sections

## Main definitions

* `SheafOfModules.HasSpannedRelationsOn`: the kernel of every epimorphism from a coproduct of copies
  of the structure sheaf is spanned by its global sections on the objects with a property `Q`.

## Main results

* `SheafOfModules.globalSectionSpan_eq_top_of_baseChangeEquiv`: if the sections over `W` are the
  base change of the global sections, then the global sections span them.

## References

* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe w v u r m t

namespace SheafOfModules

section Generic

universe uC vC

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- For every epimorphism from a coproduct of copies of the structure sheaf to `M` and every object
with the property `Q`, the sections of the kernel are spanned by restrictions of its sections over
the terminal object `T`. -/
def HasSpannedRelationsOn {T : C} (hT : IsTerminal T) (M : SheafOfModules.{m} R)
    (Q : C → Prop) : Prop :=
  ∀ (I : Type (max uC vC r m)) (P : SheafOfModules.{max uC vC r m} R)
    (ι : ∀ _ : I, uliftForPresentation.{uC, vC, r, r, max uC vC m} (unit R) ⟶ P),
    IsColimit (Cofan.mk P ι) →
    ∀ b : P ⟶ uliftForPresentation.{uC, vC, r, m, max uC vC r} M, Epi b →
    ∀ (Z : SheafOfModules.{max uC vC r m} R) (k : Z ⟶ P) (hk : k ≫ b = 0),
      IsLimit (KernelFork.ofι k hk) → ∀ W : C, Q W → Z.globalSectionSpan hT W = ⊤

/-- Let every sheaf of modules whose sections on the objects with `Q` are spanned by restrictions
from `T` be locally spanned by its sections over `T`. Then `HasSpannedRelationsOn` implies
`HasLocallySpannedRelations`. -/
theorem hasLocallySpannedRelations_of_hasSpannedRelationsOn {T : C} (hT : IsTerminal T)
    (M : SheafOfModules.{m} R) (Q : C → Prop)
    (hQ : ∀ Z : SheafOfModules.{max uC vC r m} R,
      (∀ W : C, Q W → Z.globalSectionSpan hT W = ⊤) → Z.IsLocallySpannedBySections hT)
    (h : M.HasSpannedRelationsOn hT Q) : M.HasLocallySpannedRelations hT :=
  fun I P ι hP b hb Z k hk hZ ↦ hQ Z (h I P ι hP b hb Z k hk hZ)

/-- If a surjective linear map `B ⊗[A] N(T) → N(W)` sends `1 ⊗ n` to the restriction of `n`, then
the sections over `W` are spanned by restrictions from `T`. -/
theorem globalSectionSpan_eq_top_of_baseChangeEquiv {T W : C} (hT : IsTerminal T)
    (N : SheafOfModules.{m} R) (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Module A (N.val.obj (op T))] [Module B (N.val.obj (op W))]
    (ψ : B →+* R.obj.obj (op W))
    (hψ : ∀ (b : B) (n : N.val.obj (op W)), b • n = ψ b • n)
    (e : B ⊗[A] N.val.obj (op T) →ₗ[B] N.val.obj (op W)) (he : Function.Surjective e)
    (hone : ∀ n, e ((1 : B) ⊗ₜ[A] n) = N.val.restrictₛₗ (hT.from W).op n) :
    N.globalSectionSpan hT W = ⊤ := by
  rw [globalSectionSpan_eq_span_range]
  refine Submodule.eq_top_iff'.2 fun n ↦ ?_
  obtain ⟨y, rfl⟩ := he n
  induction y with
  | tmul b x =>
    rw [show b ⊗ₜ[A] x = b • ((1 : B) ⊗ₜ[A] x) by rw [smul_tmul', smul_eq_mul, mul_one],
      map_smul, hψ, hone]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  | add y y' hy hy' => rw [map_add]; exact add_mem hy hy'

end Generic

end SheafOfModules
