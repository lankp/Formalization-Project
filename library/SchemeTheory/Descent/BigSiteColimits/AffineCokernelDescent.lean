/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineCokernelDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.BigSiteColimits.SheafifiedCokernel
public import SchemeTheory.Descent.BigSiteColimits.PresheafCokernel
public import SchemeTheory.Descent.BigSiteColimits.H1Vanishing
public import SchemeTheory.Descent.BigSiteColimits.AffineSheafCondition
public import SchemeTheory.Descent.BigSiteColimits.AffineCokernelSheafData
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Sites.Precoverage.Generates
public import Preliminaries.CommutativeAlgebra.Etale.Lifting
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardRightExact
public import Preliminaries.SitesAndSheaves.WeaklyContractible
public import SchemeTheory.Descent.BigSiteColimits.AffineFppfFaithfullyFlat
public import SchemeTheory.Descent.BigSiteColimits.AffineQuasiCompact
public import SchemeTheory.TopologiesOnSchemes.Etale.BigSiteCoverings
public import SchemeTheory.TopologiesOnSchemes.Etale.SiteAxioms
public import SchemeTheory.TopologiesOnSchemes.Fppf.SieveToFamily
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSiteCoverings
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSiteOver
public import SchemeTheory.TopologiesOnSchemes.Syntomic.BigSiteOver
public import SchemeTheory.TopologiesOnSchemes.SyntomicTopology.SiteRefinement
public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.CommutativeAlgebra.Descent.AmitsurComplex
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Descent of sections along a finite family of base changes

## Main results

* `Module.FaithfullyFlat.eq_zero_of_forall_one_tmul_eq_zero`: if a finite product of `A`-algebras is
  faithfully flat, then an element of a module is zero if its images in the base changes along the
  factors are.
* `PresheafOfModules.injective_map_of_forall_injective_baseChange`: restriction to the members of a
  finite family is injective if the sections over the members contain the base changes and the
  product of the rings is faithfully flat.
* `PresheafOfModules.isSheafFor_ofArrows_of_amitsurDiff₀`: the sheaf condition for a family from the
  Amitsur complex of a faithfully flat algebra.
* `Module.BaseChange.exists_piAddEquiv`: the base change along a finite product of algebras is the
  product of the base changes.
* `AlgebraicGeometry.algebra_isPushout_appTop_of_isPullback`: the ring of global functions of a
  fibre product of affine schemes is the tensor product.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe y z v w u t

namespace Module.FaithfullyFlat

/-- Let the product of finitely many `A`-algebras `B i` be faithfully flat over `A`. An element `m`
of an `A`-module is zero if `1 ⊗ m` is zero in `B i ⊗[A] M` for all `i`. See also
[SGA, 1 VIII 1.5]. -/
@[sga "1 IV 2.6" "(i)⇒(iv)"]
theorem eq_zero_of_forall_one_tmul_eq_zero (A : Type*) [CommRing A] (M : Type*) [AddCommGroup M]
    [Module A M] {ιi : Type*} [Finite ιi] (Bi : ιi → Type*) [∀ i, Ring (Bi i)]
    [∀ i, Algebra A (Bi i)] [Module.FaithfullyFlat A (∀ i, Bi i)] {m : M}
    (hm : ∀ i, (1 : Bi i) ⊗ₜ[A] m = 0) : m = 0 := by
  classical
  have _ := Fintype.ofFinite ιi
  rw [← Module.FaithfullyFlat.one_tmul_eq_zero_iff (A := ∀ i, Bi i) A M m]
  have h1 : TensorProduct.comm A (∀ i, Bi i) M ((1 : ∀ i, Bi i) ⊗ₜ[A] m)
      = m ⊗ₜ[A] (1 : ∀ i, Bi i) := rfl
  have h2 : TensorProduct.piRight A A M Bi (m ⊗ₜ[A] (1 : ∀ i, Bi i)) = 0 := by
    ext i
    simpa using (TensorProduct.comm A (Bi i) M).congr_arg (hm i)
  exact (TensorProduct.comm A (∀ i, Bi i) M).injective
    (by rw [h1, map_zero]; exact (TensorProduct.piRight A A M Bi).injective (by rw [h2, map_zero]))

end Module.FaithfullyFlat

namespace Module.BaseChange

/-- Isomorphisms `B i ⊗[A] M ≃ N i` for finitely many `A`-algebras `B i` give an isomorphism
`(∏ i, B i) ⊗[A] M ≃ ∏ i, N i` of abelian groups. -/
theorem exists_piAddEquiv (A : Type*) [CommRing A] (M : Type*) [AddCommGroup M] [Module A M]
    {ιi : Type*} [Finite ιi] (Bi : ιi → Type*) [∀ i, CommRing (Bi i)]
    [∀ i, Algebra A (Bi i)] (Ni : ιi → Type*) [∀ i, AddCommGroup (Ni i)]
    (e : ∀ i, Bi i ⊗[A] M ≃+ Ni i) :
    ∃ E : (∀ i, Bi i) ⊗[A] M ≃+ (∀ i, Ni i),
      ∀ (b : ∀ i, Bi i) (m : M) (i : ιi), E (b ⊗ₜ[A] m) i = e i (b i ⊗ₜ[A] m) := by
  classical
  have _ := Fintype.ofFinite ιi
  refine ⟨AddEquiv.trans
      ((TensorProduct.comm A (∀ i, Bi i) M).trans (TensorProduct.piRight A A M Bi)).toAddEquiv
      ((AddEquiv.piCongrRight fun i ↦ (TensorProduct.comm A M (Bi i)).toAddEquiv).trans
        (AddEquiv.piCongrRight e)),
    fun b m i ↦ ?_⟩
  change e i (TensorProduct.comm A M (Bi i)
    (TensorProduct.piRight A A M Bi (TensorProduct.comm A (∀ i, Bi i) M
      (b ⊗ₜ[A] m)) i)) = e i (b i ⊗ₜ[A] m)
  rfl

end Module.BaseChange

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{z}}

/-- Let `B i ⊗[A] N(T)` inject into `N(W i)` for a finite family `{W i ⟶ T}`, with `1 ⊗ n` mapped to
the restriction of `n`. If the product of the `B i` is faithfully flat over `A`, then a section over
`T` is determined by its restrictions to the `W i`. -/
theorem injective_map_of_forall_injective_baseChange
    {N : PresheafOfModules.{y} R} {T : C} {ιi : Type*} [Finite ιi] {W : ιi → C}
    (g : ∀ i, W i ⟶ T) (A : Type*) [CommRing A] [Module A (N.obj (op T))]
    (Bi : ιi → Type*) [∀ i, CommRing (Bi i)] [∀ i, Algebra A (Bi i)]
    [Module.FaithfullyFlat A (∀ i, Bi i)]
    (e : ∀ i, Bi i ⊗[A] N.obj (op T) →+ N.obj (op (W i)))
    (he : ∀ i, Function.Injective (e i))
    (hone : ∀ (i) (n), e i ((1 : Bi i) ⊗ₜ[A] n) = N.restrictₛₗ (g i).op n) :
    Function.Injective fun n : N.obj (op T) ↦ fun i ↦ N.map (g i).op n := by
  intro n n' hnn'
  refine sub_eq_zero.1
    (Module.FaithfullyFlat.eq_zero_of_forall_one_tmul_eq_zero A _ Bi fun i ↦ he i ?_)
  rw [map_zero, hone i]
  have h : N.restrictₛₗ (g i).op n = N.restrictₛₗ (g i).op n' := congrFun hnn' i
  rw [map_sub, h, sub_self]

/-- Let `Sa` be a faithfully flat `A`-algebra. The sheaf condition holds for `{W i ⟶ T}` if
`Sa ⊗[A] N(T)` is the product of the sections over the `W i`, `Sa ⊗[A] Sa ⊗[A] N(T)` injects into
the product of the sections over objects `Pb i j` over `W i` and `W j`, and the first differential
of the Amitsur complex is the difference of the two restrictions. -/
theorem isSheafFor_ofArrows_of_amitsurDiff₀
    {N : PresheafOfModules.{y} R} {T : C} {ιi : Type*} {W : ιi → C} (g : ∀ i, W i ⟶ T)
    (A Sa : Type*) [CommRing A] [CommRing Sa] [Algebra A Sa] [Module.FaithfullyFlat A Sa]
    [Module A (N.obj (op T))]
    (Pb : ιi → ιi → C) (pr₁ : ∀ i j, Pb i j ⟶ W i) (pr₂ : ∀ i j, Pb i j ⟶ W j)
    (hpr : ∀ i j, pr₁ i j ≫ g i = pr₂ i j ≫ g j)
    (eW : Sa ⊗[A] N.obj (op T) →+ (∀ i, N.obj (op (W i)))) (heW : Function.Bijective eW)
    (heWone : ∀ (n : N.obj (op T)) i, eW ((1 : Sa) ⊗ₜ[A] n) i = N.map (g i).op n)
    (eV : Sa ⊗[A] (Sa ⊗[A] N.obj (op T)) →+ (∀ i j, N.obj (op (Pb i j))))
    (heV : Function.Injective eV)
    (hd₀ : ∀ (c : Sa ⊗[A] N.obj (op T)) i j,
      eV (Module.Descent.amitsurDiff₀ A Sa (N.obj (op T)) c) i j
        = N.restrictₛₗ (pr₁ i j).op (eW c i) - N.restrictₛₗ (pr₂ i j).op (eW c j)) :
    Presieve.IsSheafFor (N.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{y})
      (Presieve.ofArrows W g) := by
  rw [Presieve.isSheafFor_arrows_iff]
  intro s hs
  obtain ⟨c, hc⟩ := heW.2 s
  have hz : Module.Descent.amitsurDiff₀ A Sa (N.obj (op T)) c = 0 := by
    refine heV (funext fun i ↦ funext fun j ↦ ?_)
    have hcompat : N.restrictₛₗ (pr₁ i j).op (s i) = N.restrictₛₗ (pr₂ i j).op (s j) :=
      hs i j (Pb i j) (pr₁ i j) (pr₂ i j) (hpr i j)
    rw [hd₀ c i j, hc, hcompat, sub_self]
    exact (congrFun (congrFun (map_zero eV) i) j).symm
  obtain ⟨n, hn⟩ := (Module.Descent.exact_amitsur_degree_zero A Sa (N.obj (op T)) c).1 hz
  have hone : (1 : Sa) ⊗ₜ[A] n = c := hn
  have hres : ∀ i, N.map (g i).op n = s i := fun i ↦ by rw [← heWone n i, hone, hc]
  refine ⟨n, hres, ?_⟩
  change ∀ n' : N.obj (op T), (∀ i, N.map (g i).op n' = s i) → n' = n
  intro n' hn'
  refine sub_eq_zero.1 ((Module.FaithfullyFlat.one_tmul_eq_zero_iff (A := Sa) A
    (N.obj (op T)) (n' - n)).1 (heW.1 (funext fun i ↦ ?_)))
  rw [map_zero, heWone (n' - n) i, map_sub, hres i, hn' i]
  exact sub_self _

end PresheafOfModules

namespace AlgebraicGeometry

/-- The ring of global functions of a fibre product of affine schemes is the tensor product of those
of the factors over that of the base. -/
theorem algebra_isPushout_appTop_of_isPullback {X Y Z Pb : Scheme.{u}} [IsAffine X] [IsAffine Y]
    [IsAffine Z] {fst : Pb ⟶ X} {snd : Pb ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g)
    [Algebra Γ(Z, ⊤) Γ(X, ⊤)] [Algebra Γ(Z, ⊤) Γ(Y, ⊤)] [Algebra Γ(X, ⊤) Γ(Pb, ⊤)]
    [Algebra Γ(Y, ⊤) Γ(Pb, ⊤)] [Algebra Γ(Z, ⊤) Γ(Pb, ⊤)]
    [IsScalarTower Γ(Z, ⊤) Γ(X, ⊤) Γ(Pb, ⊤)] [IsScalarTower Γ(Z, ⊤) Γ(Y, ⊤) Γ(Pb, ⊤)]
    (hf : algebraMap Γ(Z, ⊤) Γ(X, ⊤) = f.appTop.hom)
    (hg : algebraMap Γ(Z, ⊤) Γ(Y, ⊤) = g.appTop.hom)
    (hfst : algebraMap Γ(X, ⊤) Γ(Pb, ⊤) = fst.appTop.hom)
    (hsnd : algebraMap Γ(Y, ⊤) Γ(Pb, ⊤) = snd.appTop.hom) :
    Algebra.IsPushout Γ(Z, ⊤) Γ(X, ⊤) Γ(Y, ⊤) Γ(Pb, ⊤) := by
  refine CommRingCat.isPushout_iff_isPushout.1 ?_
  rw [hf, hg, hfst, hsnd]
  simpa using isPushout_appTop_of_isPullback h

end AlgebraicGeometry
