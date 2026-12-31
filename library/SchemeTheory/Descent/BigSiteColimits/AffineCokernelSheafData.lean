/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineCokernelSheafData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.BigSiteColimits.SheafifiedCokernel
public import SchemeTheory.Descent.BigSiteColimits.PresheafCokernel
public import SchemeTheory.Descent.BigSiteColimits.H1Vanishing
public import SchemeTheory.Descent.BigSiteColimits.AffineSheafCondition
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
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import SchemeTheory.Descent.BigSiteColimits.AffinePresentationExact
public import SchemeTheory.Descent.BigSiteColimits.FiniteDisjointSections

/-!
# Surjectivity on sections and the presheaf cokernel

Let `a : Q ⟶ P` and `b : P ⟶ N` be morphisms of sheaves of modules with composite zero.

## Main results

* `CategoryTheory.Presieve.isSeparatedFor_ofArrows_of_injective`: a presheaf is separated for a
  family if the restriction to its members is injective.
* `SheafOfModules.surjective_val_app_of_forall_exists_isSheafFor_arrows`: `b` is surjective on the
  sections over `W` if every section of `N` over `W` lifts to the presheaf cokernel of `a` on a
  covering for which this presheaf satisfies the sheaf condition.

## References

* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w' z w v u r m

namespace CategoryTheory.Presieve

/-- A presheaf is separated for a family of morphisms if the restriction to the members is
injective. -/
theorem isSeparatedFor_ofArrows_of_injective {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w}
    {X : C} {I : Type w'} {Y : I → C} (g : ∀ i, Y i ⟶ X)
    (hinj : Function.Injective fun s : F.obj (Opposite.op X) ↦ fun i ↦ F.map (g i).op s) :
    IsSeparatedFor F (Presieve.ofArrows Y g) := fun _ _t₁ _t₂ ht₁ ht₂ ↦
  hinj (funext fun i ↦ (ht₁ (g i) (ofArrows.mk i)).trans (ht₂ (g i) (ofArrows.mk i)).symm)

end CategoryTheory.Presieve

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}
  {Q P N : SheafOfModules.{m} R}

/-- The composite of the projection to the presheaf cokernel of `a` with the morphism to `N` is `b`
on sections. -/
theorem cokernelDesc_app_π_app (a : Q ⟶ P) (b : P ⟶ N) (hab' : a.val ≫ b.val = 0) (X : Cᵒᵖ)
    (q : P.val.obj X) :
    (cokernel.desc a.val b.val hab').app X ((cokernel.π a.val).app X q) = b.val.app X q := by
  have h : ((cokernel.π a.val ≫ cokernel.desc a.val b.val hab').app X) q = b.val.app X q := by
    conv_lhs => rw [cokernel.π_desc]
  rwa [PresheafOfModules.comp_app] at h

/-- If the morphism from the presheaf cokernel of `a` to `N` is surjective on the sections over `X`,
then so is `b`. -/
theorem surjective_val_app_of_surjective_app_cokernelDesc (a : Q ⟶ P) (b : P ⟶ N)
    (hab' : a.val ≫ b.val = 0) (X : Cᵒᵖ)
    (h : Function.Surjective ((cokernel.desc a.val b.val hab').app X)) :
    Function.Surjective (b.val.app X) := fun n ↦ by
  obtain ⟨s, hs⟩ := h n
  obtain ⟨q, hq⟩ := PresheafOfModules.surjective_of_epi (cokernel.π a.val) X s
  exact ⟨q, by rw [← cokernelDesc_app_π_app a b hab' X q, hq]; exact hs⟩

/-- Let the morphism from the presheaf cokernel of `a` to `N` be locally injective. Then `b` is
surjective on the sections over `W` if every section of `N` over `W` has a covering of `W` such that
the section lifts to the cokernel on the members, the cokernel satisfies the sheaf condition for the
covering, and it is separated on the fibre products of the members. -/
theorem surjective_val_app_of_forall_exists_isSheafFor_arrows (a : Q ⟶ P) (b : P ⟶ N)
    (hab' : a.val ≫ b.val = 0) {W : C}
    (hloc : ∀ (Z : C) (s t : (cokernel a.val).obj (op Z)),
      (cokernel.desc a.val b.val hab').app (op Z) s
          = (cokernel.desc a.val b.val hab').app (op Z) t →
        ∃ T : Sieve Z, T ∈ J Z ∧ ∀ ⦃V : C⦄ (f : V ⟶ Z), T f →
          (cokernel a.val).map f.op s = (cokernel a.val).map f.op t)
    (h : ∀ n : N.val.obj (op W), ∃ (I : Type w') (Y : I → C) (g : ∀ i, Y i ⟶ W),
      ∃ _ : (Presieve.ofArrows Y g).HasPairwisePullbacks,
        Presieve.IsSheafFor
            ((cokernel a.val).presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{m})
            (Presieve.ofArrows Y g) ∧
          Sieve.ofArrows Y g ∈ J W ∧
          (∀ (i j : I) (T : Sieve (CategoryTheory.Limits.pullback (g i) (g j))),
              T ∈ J (CategoryTheory.Limits.pullback (g i) (g j)) →
            Presieve.IsSeparatedFor
              ((cokernel a.val).presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{m})
              (T : Presieve (CategoryTheory.Limits.pullback (g i) (g j)))) ∧
          ∀ i, ∃ s : (cokernel a.val).obj (op (Y i)),
            (cokernel.desc a.val b.val hab').app (op (Y i)) s = N.val.map (g i).op n) :
    Function.Surjective (b.val.app (op W)) :=
  surjective_val_app_of_surjective_app_cokernelDesc a b hab' (op W)
    (Presheaf.surjective_app_of_forall_exists_isSheafFor_arrows
      (F := (cokernel a.val).presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{m})
      (G := N.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{m})
      (Functor.whiskerRight ((PresheafOfModules.toPresheaf R.obj).map
        (cokernel.desc a.val b.val hab')) (CategoryTheory.forget AddCommGrpCat.{m})) J
      (fun Z s t hst ↦ hloc Z s t hst)
      fun n ↦ by
        obtain ⟨I, Y, g, hpb, hsh, hcov, hsep, hn⟩ := h n
        exact ⟨I, Y, g, hpb, hsh, (N.isSheafFor_ofArrows g hcov).isSeparatedFor, hsep, hn⟩)

end SheafOfModules
