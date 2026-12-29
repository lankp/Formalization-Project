/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineCokernelSheafData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.Descent.BigSiteColimits.AffinePresentationExact
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Preliminaries.Categories.FibredOneMorphism
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Preliminaries.Categories.FiberedInGroupoids
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Stacks.Sites.Stack.InheritedSite
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Preliminaries.SetTheory.Cutoff
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Logic.Small.Basic
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness
public import Preliminaries.Stacks.FiberedCategory.Inertia
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import SchemeTheory.TopologiesOnSchemes.Fppf.StandardCoverings
public import Mathlib.AlgebraicGeometry.Limits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteProperties
public import SchemeTheory.Descent.BaseSites
public import SchemeTheory.Descent.BigSiteColimits.AffineQuasiCompact
public import Mathlib.CategoryTheory.Sites.Precoverage.Generates
public import SchemeTheory.Descent.BigSiteColimits.AffineSheafCondition
public import SchemeTheory.Descent.BigSiteColimits.SheafifiedCokernel
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.SitesAndSheaves.WeaklyContractible

/-!
# Surjectivity on sections of a presenting morphism from the sheaf condition at one affine object

Let `b : P ⟶ N` be an epimorphism of sheaves of modules on a slice of the fppf site associated
with a category fibred in groupoids over a big fppf category of schemes, let `a : Q ⟶ P` satisfy
`a.val ≫ b.val = 0`, and let `θ` be the morphism from the cokernel of `a.val` computed in
presheaves of modules to `N` which the universal property produces.  Surjectivity of `b` on the
sections over an object is equivalent to surjectivity of `θ` there, the projection onto a
presheaf cokernel being surjective on sections by construction, and
`CategoryTheory.Presheaf.surjective_app_of_forall_exists_isSheafFor_arrows` reduces surjectivity
of `θ` over an object to four statements: local injectivity of `θ`, the sheaf condition for the
presheaf cokernel for one covering family of that object, separatedness of the presheaf cokernel
over the pairwise fibre products of that family, and a lift of the section over each member of
the family.

This file discharges the last of the four and assembles the other three, in a form in which every
object they speak of is affine.  The family is produced from local surjectivity of an epimorphism
of sheaves of modules, refined to a finite family of affine objects inside the sieve over whose
arrows the section lifts; the fibre product of two affine objects over an affine object of a slice
is again affine, so separatedness is only ever asked for at affine objects; and the target of `θ`
is a sheaf, so separatedness for it is free.  What is left over is exactly the sheaf condition and
the separatedness, both at affine objects, which is where the Amitsur complex of a faithfully flat
ring map computes everything.

## Main results

* `CategoryTheory.Presieve.isSeparatedFor_ofArrows_of_injective`: **separatedness for a family of
  arrows is injectivity of the joint restriction map.**
* `SheafOfModules.cokernelDesc_app_π_app`: the composite of the projection onto the presheaf
  cokernel with the induced morphism is the presenting morphism, on sections.
* `SheafOfModules.surjective_val_app_of_surjective_app_cokernelDesc`: **the presenting morphism
  is surjective on the sections over an object as soon as the morphism out of the presheaf
  cokernel is.**
* `SheafOfModules.surjective_val_app_of_forall_exists_isSheafFor_arrows`: the same reduction
  carried through `CategoryTheory.Presheaf.surjective_app_of_forall_exists_isSheafFor_arrows`, so
  that what is asked for is one covering family per section.

## Implementation notes

Local injectivity of the morphism out of the presheaf cokernel is taken in the explicit
`∃ T ∈ J Z, ∀ f, T f → …` shape of the corresponding hypothesis of
`CategoryTheory.Presheaf.surjective_app_of_forall_exists_isSheafFor_arrows`, rather than through
`CategoryTheory.Presheaf.IsLocallyInjective`, so that the statements here are independent of
which of the two a caller holds; it is a hypothesis of the intermediate statements and is
discharged in the last one by
`SheafOfModules.exists_mem_forall_map_eq_of_cokernelDesc_app_eq`.

The covering family is indexed by `Fin k`: it comes from
`AlgebraicGeometry.FibredSite.exists_finite_affine_ofArrows_le_over`, which cuts a covering sieve
of an affine object down to a finite family of affine objects, and finiteness is what makes the
index type that small.  The index universe of the family of
`CategoryTheory.Presheaf.surjective_app_of_forall_exists_isSheafFor_arrows` is free, so no
universe lift is involved.

The two sheafification conditions on the slice are instance arguments rather than being produced
here.  They hold on every slice of the associated site by
`AlgebraicGeometry.FibredSite.hasWeakSheafify_over` and
`AlgebraicGeometry.FibredSite.wEqualsLocallyBijective_over`, but only in the universe of the
schemes, whereas the statements below leave the universe of the module sections free.

## References

* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 06WN](https://stacks.math.columbia.edu/tag/06WN)
* [Stacks Project, Tag 06WV](https://stacks.math.columbia.edu/tag/06WV)
* [Stacks Project, Tag 06WY](https://stacks.math.columbia.edu/tag/06WY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w' z w v u r m

namespace CategoryTheory.Presieve

/-- **Separatedness for a family of arrows is injectivity of the joint restriction map.**  Two
amalgamations of a family of elements have the same restriction along each arrow of the family,
namely the element the family assigns to it, so a presheaf whose joint restriction map to the
members is injective has at most one amalgamation.

For the sections of a presheaf of modules composed with the forgetful functor to sets the joint
restriction map is the one of `SheafOfModules.injective_restrict`, so this is the translation
between separatedness for a covering family and injectivity of restriction to its members. -/
theorem isSeparatedFor_ofArrows_of_injective {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w}
    {X : C} {I : Type w'} {Y : I → C} (g : ∀ i, Y i ⟶ X)
    (hinj : Function.Injective fun s : F.obj (Opposite.op X) => fun i => F.map (g i).op s) :
    IsSeparatedFor F (Presieve.ofArrows Y g) := fun _ _t₁ _t₂ ht₁ ht₂ =>
  hinj (funext fun i => (ht₁ (g i) (ofArrows.mk i)).trans (ht₂ (g i) (ofArrows.mk i)).symm)

end CategoryTheory.Presieve

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}
  {Q P N : SheafOfModules.{m} R}

/-- The projection onto the cokernel of `a.val` computed in presheaves of modules, followed by
the morphism to `N` which the universal property produces, is `b.val` on the sections over every
object.  This is the definitional equation behind both statements below, named so that it can be
rewritten with. -/
theorem cokernelDesc_app_π_app (a : Q ⟶ P) (b : P ⟶ N) (hab' : a.val ≫ b.val = 0) (X : Cᵒᵖ)
    (q : P.val.obj X) :
    (cokernel.desc a.val b.val hab').app X ((cokernel.π a.val).app X q) = b.val.app X q := by
  have h : ((cokernel.π a.val ≫ cokernel.desc a.val b.val hab').app X) q = b.val.app X q := by
    conv_lhs => rw [cokernel.π_desc]
  rwa [PresheafOfModules.comp_app] at h

/-- **A presenting morphism is surjective on the sections over an object as soon as the morphism
out of the presheaf cokernel is.**  The projection onto a cokernel of presheaves of modules is
surjective on the sections over every object, being an epimorphism computed object by object, and
the presenting morphism is its composite with the morphism out of the cokernel. -/
theorem surjective_val_app_of_surjective_app_cokernelDesc (a : Q ⟶ P) (b : P ⟶ N)
    (hab' : a.val ≫ b.val = 0) (X : Cᵒᵖ)
    (h : Function.Surjective ((cokernel.desc a.val b.val hab').app X)) :
    Function.Surjective (b.val.app X) := fun n => by
  obtain ⟨s, hs⟩ := h n
  obtain ⟨q, hq⟩ := PresheafOfModules.surjective_of_epi (cokernel.π a.val) X s
  exact ⟨q, by rw [← cokernelDesc_app_π_app a b hab' X q, hq]; exact hs⟩

/-- **Surjectivity of a presenting morphism on the sections over an object from one covering
family per section.**  For each section of `N` over `W` a covering family of `W` is required,
carrying the sheaf condition for the cokernel of `a.val` computed in presheaves of modules,
separatedness of that cokernel over the pairwise fibre products of the family, and a lift of the
section to the cokernel over each member; together with local injectivity of the morphism from the
cokernel to `N`, this makes `b` surjective on the sections over `W`.

This is `CategoryTheory.Presheaf.surjective_app_of_forall_exists_isSheafFor_arrows` for the
morphism out of the presheaf cokernel, read back through
`SheafOfModules.surjective_val_app_of_surjective_app_cokernelDesc`; separatedness of `N` for the
family is free because `N` is a sheaf, so it is not a hypothesis. -/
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
      (fun Z s t hst => hloc Z s t hst)
      fun n => by
        obtain ⟨I, Y, g, hpb, hsh, hcov, hsep, hn⟩ := h n
        exact ⟨I, Y, g, hpb, hsh, (N.isSheafFor_ofArrows g hcov).isSeparatedFor, hsep, hn⟩)

end SheafOfModules

end
