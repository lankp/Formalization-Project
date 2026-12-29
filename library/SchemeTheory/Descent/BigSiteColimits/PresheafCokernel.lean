/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/PresheafCokernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import SchemeTheory.Descent.BigSiteColimits.CechAmitsur
public import SchemeTheory.Descent.BigSiteColimits.FiniteDisjointSections
public import SchemeTheory.Descent.BigSiteColimits.SheafBaseChange

/-!
# Sections of the presheaf cokernel of a presentation

A global presentation of a sheaf of modules exhibits it as the cokernel, *in sheaves of modules*,
of a map `a` between two coproducts of copies of the structure sheaf.  That cokernel is a
sheafification, so none of its sections is computable from the presentation.  The cokernel of the
same map taken *in presheaves of modules* has, by construction, the sections
`coker (a.val.app X)` at every object, and this file computes those sections.

The reason this is the useful object is that a presheaf cokernel is a presheaf while its two
*sources* are sheaves.  Every tool applies to the sources — the sections of a coproduct of copies
of the structure sheaf over an object with the finite subcovering property
(`SheafOfModules.tautBasis`), the sheaf condition for a family of disjoint subobjects
(`SheafOfModules.surjective_restrict`) — and no sheaf property of the cokernel is used before it
is proved.  The three computations below are, in that order:

*Base change.*  Over a morphism `h : W ⟶ T` between two objects with the finite subcovering
property the sections of the presheaf cokernel over `W` are the base change of its sections over
`T` along the corresponding map of rings.  This is
`SheafOfModules.exists_baseChangeEquiv_of_presentation` with its four exactness hypotheses
discharged: that the presenting map is surjective on sections over either object, kills the
composite with the relation map, and has for kernel the values of the relation map, is exactly
what being a presheaf cokernel says.  No flatness and no cohomology are involved; what the two
objects must be is the two objects over which the tautological generators are a basis.

*Finite disjoint unions.*  Restriction to the members of a covering family of pairwise disjoint
subobjects is bijective on the sections of the presheaf cokernel.  Both halves are the
corresponding statement for the two *sheaves* of the presentation plus the cokernel property:
surjectivity lifts a family of sections through the presenting map, glues the lifts on the
sources, and pushes the result forward; injectivity corrects a lift whose restrictions are values
of the relation map by a section of the relation sheaf glued from those values.

*The sheaf condition for a single covering morphism.*  Given the base-change comparison over `W`
and an injection of the degree-one term of the Amitsur complex into the sections over a double
self-product, degree-zero exactness of that complex
(`PresheafOfModules.exists_restrictₛₗ_eq_of_cechDiff₀_eq_zero`) makes a compatible section over
`W` the restriction of a section over `T`, and faithful flatness makes that section unique.  Both
halves together are `CategoryTheory.Presieve.IsSheafFor` for the one-element covering.

## Main definitions

* `PresheafOfModules.IsPresheafCokernel`: a morphism of presheaves of modules is surjective on the
  sections over every object and has for kernel there the values of a given morphism.

## Main results

* `PresheafOfModules.isPresheafCokernel_cokernelπ`: **the cokernel of a morphism of presheaves of
  modules is a presheaf cokernel**, that is, it is computed object by object.
* `SheafOfModules.exists_baseChangeEquiv_of_isPresheafCokernel`: **the sections of the presheaf
  cokernel of a presentation over a covering object are the base change of its sections over the
  base**, with no exactness hypothesis.

## Implementation notes

`PresheafOfModules.IsPresheafCokernel` is a property of a morphism the caller already has, not a
construction: a caller may use the categorical cokernel, for which
`PresheafOfModules.isPresheafCokernel_cokernelπ` supplies the property, or any pointwise quotient
it finds more convenient.  The property is stated with `Function.Exact`, from which the two
inclusions are read off by `PresheafOfModules.IsPresheafCokernel.app_app_eq_zero` and
`PresheafOfModules.IsPresheafCokernel.mem_range_of_app_eq_zero`.

The commutative rings, the module structures on the sections and the readings of the morphisms of
the presentation as maps of those modules are taken as explicit data, as in
`SchemeTheory.Descent.BigSiteColimits.SheafBaseChange`: a
`SheafOfModules.{m} R` has `R : Sheaf J RingCat`, so its sections carry a ring and nothing more,
while a base change needs a commutative ring and an algebra, and on a big site of schemes those
are present only through `CategoryTheory.forget₂ CommRingCat RingCat`, which instance search does
not unfold.

The last two results need no topology and no sheaf among their data, so they are stated for a
presheaf of rings rather than for a sheaf of rings.

## References

* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 06WN](https://stacks.math.columbia.edu/tag/06WN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe w u v r m t

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{r}}

/-- A morphism `π : N ⟶ Q` of presheaves of modules is a *presheaf cokernel* of `f : M ⟶ N` when
over every object it is surjective and its kernel is the set of values of `f`.  Equivalently, `Q`
is the cokernel of `f` computed object by object, with no sheafification.

This is weaker than being the cokernel of `f` in a category of *sheaves* of modules, and it is
the property under which the sections of a presentation are computable: exactness of the sections
of the presentation is part of the definition rather than something to be proved. -/
structure IsPresheafCokernel {M N Q : PresheafOfModules.{m} R} (f : M ⟶ N) (π : N ⟶ Q) :
    Prop where
  /-- `π` is surjective on the sections over every object. -/
  surjective (X : Cᵒᵖ) : Function.Surjective (π.app X)
  /-- The kernel of `π` over an object is the set of values of `f` there. -/
  exact (X : Cᵒᵖ) : Function.Exact (f.app X).hom (π.app X).hom

namespace IsPresheafCokernel

variable {M N Q : PresheafOfModules.{m} R} {f : M ⟶ N} {π : N ⟶ Q}

/-- A presheaf cokernel of `f` kills the values of `f`. -/
lemma app_app_eq_zero (hπ : IsPresheafCokernel f π) (X : Cᵒᵖ) (x : M.obj X) :
    π.app X (f.app X x) = 0 :=
  (hπ.exact X).apply_apply_eq_zero x

/-- A section killed by a presheaf cokernel of `f` is a value of `f`. -/
lemma mem_range_of_app_eq_zero (hπ : IsPresheafCokernel f π) (X : Cᵒᵖ) {y : N.obj X}
    (hy : π.app X y = 0) : y ∈ LinearMap.range (f.app X).hom :=
  (hπ.exact X y).1 hy

end IsPresheafCokernel

/-- **The cokernel of a morphism of presheaves of modules is computed object by object.**
Evaluation at an object preserves finite colimits, so it carries the cokernel cofork to a
cokernel cofork of modules; the projection onto a cokernel of modules is surjective with kernel
the range of the map. -/
theorem isPresheafCokernel_cokernelπ {M N : PresheafOfModules.{m} R} (f : M ⟶ N) :
    IsPresheafCokernel f (cokernel.π f) := by
  refine ⟨fun X => surjective_of_epi _ X, fun X => ?_⟩
  have hc := CokernelCofork.mapIsColimit _ (cokernelIsCokernel f) (evaluation.{m} R X)
  have hz : (evaluation.{m} R X).map f ≫ (evaluation.{m} R X).map (cokernel.π f) = 0 := by
    rw [← Functor.map_comp, cokernel.condition, Functor.map_zero]
  have hex := (ShortComplex.mk _ _ hz).exact_of_g_is_cokernel hc
  rw [ShortComplex.moduleCat_exact_iff] at hex
  intro y
  refine ⟨fun hy => hex y hy, ?_⟩
  rintro ⟨x, hx⟩
  rw [← hx]
  exact congr($hz x)

end PresheafOfModules

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- A morphism of presheaves of modules commutes with restriction. -/
private theorem app_restrictₛₗ {M N : PresheafOfModules.{m} R.obj} (f : M ⟶ N) {X Y : Cᵒᵖ}
    (g : X ⟶ Y) (x : M.obj X) : f.app Y (M.restrictₛₗ g x) = N.restrictₛₗ g (f.app X x) :=
  PresheafOfModules.naturality_apply f g x

section Presentation

variable {T W : C} {K I : Type w} {Q P : SheafOfModules.{max t r} R}
  {N : PresheafOfModules.{max t r} R.obj}
  (κ : ∀ _ : K, uliftForPresentation.{u, v, r, r, t} (unit R) ⟶ Q)
  (ι : ∀ _ : I, uliftForPresentation.{u, v, r, r, t} (unit R) ⟶ P)
  (h : W ⟶ T) (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
  [Module A (Q.val.obj (op T))] [Module A (P.val.obj (op T))] [Module A (N.obj (op T))]
  [Module A (Q.val.obj (op W))] [Module B (Q.val.obj (op W))]
  [IsScalarTower A B (Q.val.obj (op W))]
  [Module A (P.val.obj (op W))] [Module B (P.val.obj (op W))]
  [IsScalarTower A B (P.val.obj (op W))]
  [Module A (N.obj (op W))] [Module B (N.obj (op W))]
  [IsScalarTower A B (N.obj (op W))]
  (basQT : Module.Basis K A (Q.val.obj (op T))) (basQW : Module.Basis K B (Q.val.obj (op W)))
  (basPT : Module.Basis I A (P.val.obj (op T))) (basPW : Module.Basis I B (P.val.obj (op W)))
  (hbasQT : ∀ k, basQT k = tautGen κ k (op T)) (hbasQW : ∀ k, basQW k = tautGen κ k (op W))
  (hbasPT : ∀ i, basPT i = tautGen ι i (op T)) (hbasPW : ∀ i, basPW i = tautGen ι i (op W))
  (rQ : Q.val.obj (op T) →ₗ[A] Q.val.obj (op W))
  (hrQ : ∀ x, rQ x = Q.val.restrictₛₗ h.op x)
  (rP : P.val.obj (op T) →ₗ[A] P.val.obj (op W))
  (hrP : ∀ x, rP x = P.val.restrictₛₗ h.op x)
  (rN : N.obj (op T) →ₗ[A] N.obj (op W))
  (hrN : ∀ x, rN x = N.restrictₛₗ h.op x)

include hbasQT hbasQW hbasPT hbasPW hrQ hrP hrN in
/-- **The sections of the presheaf cokernel of a presentation over a covering object are the base
change of its sections over the base.**  This is
`SheafOfModules.exists_baseChangeEquiv_of_exact_sections` for the presheaf cokernel, where the
four exactness conditions on the sections of the presentation are not hypotheses: they are what
`PresheafOfModules.IsPresheafCokernel` says.  What remains asked for is the data identifying the
sections of the two coproducts of the presentation over the two objects with free modules, which
is `SheafOfModules.tautBasis` at an object with the finite subcovering property, and the readings
of the two morphisms and of the three restriction maps over the commutative rings the caller has
identified the rings of sections with.

No flatness of `B` over `A` is used, and nothing compares the sections of the presheaf cokernel
at two different objects: the conclusion is produced from statements about one presentation at one
object. -/
theorem exists_baseChangeEquiv_of_isPresheafCokernel (a : Q ⟶ P) (π : P.val ⟶ N)
    (hπ : PresheafOfModules.IsPresheafCokernel a.val π)
    (aT : Q.val.obj (op T) →ₗ[A] P.val.obj (op T))
    (haT : ∀ q, aT q = a.val.app (op T) q)
    (bT : P.val.obj (op T) →ₗ[A] N.obj (op T))
    (hbT : ∀ p, bT p = π.app (op T) p)
    (aW : Q.val.obj (op W) →ₗ[B] P.val.obj (op W))
    (haW : ∀ q, aW q = a.val.app (op W) q)
    (bW : P.val.obj (op W) →ₗ[B] N.obj (op W))
    (hbW : ∀ p, bW p = π.app (op W) p) :
    ∃ e : B ⊗[A] N.obj (op T) ≃ₗ[B] N.obj (op W),
      ∀ n, e ((1 : B) ⊗ₜ[A] n) = N.restrictₛₗ h.op n := by
  have hsqa : ∀ q, rP (aT q) = aW (rQ q) := fun q => by
    rw [haT, hrP, haW, hrQ, app_restrictₛₗ]
  have hsqb : ∀ p, rN (bT p) = bW (rP p) := fun p => by
    rw [hbT, hrN, hbW, hrP, app_restrictₛₗ]
  have hsurjT : Function.Surjective bT := by
    rw [show ⇑bT = π.app (op T) from funext hbT]
    exact hπ.surjective _
  have hsurjW : Function.Surjective bW := by
    rw [show ⇑bW = π.app (op W) from funext hbW]
    exact hπ.surjective _
  have hzero : ∀ q, bT (aT q) = 0 := fun q => by
    rw [hbT, haT]
    exact hπ.app_app_eq_zero (op T) q
  have hexW : ∀ p, bW p = 0 → p ∈ LinearMap.range aW := fun p hp => by
    obtain ⟨q, hq⟩ := hπ.mem_range_of_app_eq_zero (op W) (y := p) (by rw [← hbW]; exact hp)
    exact ⟨q, by rw [haW]; exact hq⟩
  exact ⟨Module.BaseChange.baseChangeEquivOfPresentation aT bT aW bW rQ rP rN hsqa hsqb
      (bijective_liftBaseChange_of_tautBasis κ h A B basQT basQW hbasQT hbasQW rQ hrQ)
      (bijective_liftBaseChange_of_tautBasis ι h A B basPT basPW hbasPT hbasPW rP hrP)
      hsurjT hsurjW hzero hexW,
    fun n => (Module.BaseChange.baseChangeEquivOfPresentation_one_tmul aT bT aW bW rQ rP rN
      hsqa hsqb _ _ hsurjT hsurjW hzero hexW n).trans (hrN n)⟩

end Presentation

end SheafOfModules

end
