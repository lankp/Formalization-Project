/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Cech/ComplexAlongAFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.Cech.ComplexAlongASliceFunctor

/-!
# The Čech complex along a functor between sites

Let `u : C ⥤ D` be a functor, let `{U_i ⟶ U}` be a family of morphisms of `C`, and let `I` be a
presheaf on `D`. If `u` preserves the iterated fibre products of the family, then the Čech complex
of `I` for the family `{u(U_i) ⟶ u(U)}` is isomorphic to the Čech complex of `u ⋙ I` for
`{U_i ⟶ U}`.

## Main definitions

* `DCAG.CechSite.cechProductMapOfFunctor`: the morphism from `u(U_{i_0} ×_U ⋯ ×_U U_{i_p})` to
  `u(U_{i_0}) ×_{u(U)} ⋯ ×_{u(U)} u(U_{i_p})`.
* `DCAG.CechSite.cechComplexIsoOfFunctor` and `DCAG.CechSite.cechCohomologyIsoOfFunctor`: the
  isomorphisms of Čech complexes and of Čech cohomology.

## References

* [Stacks Project, Tag 03AM](https://stacks.math.columbia.edu/tag/03AM)
* [Stacks Project, Tag 00WV](https://stacks.math.columbia.edu/tag/00WV)
-/

@[expose] public section

universe w v v₂ v' u u₂ u'

namespace DCAG.CechSite

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local implicit_reducible] CategoryTheory.PreZeroHypercover.map

variable {C : Type u} [Category.{v} C] {D : Type u₂} [Category.{v₂} D] (u : C ⥤ D) {X : C}
  (E : PreZeroHypercover.{w} X)
  [hE : ∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct fun a ↦ Over.mk (E.f (i a))]
  [hEu : ∀ (n : ℕ) (i : Fin (n + 1) → (E.map u).I₀), HasProduct fun a ↦ Over.mk ((E.map u).f (i a))]

/-- The morphism `u(U_{i_0} ×_U ⋯ ×_U U_{i_n}) ⟶ u(U_{i_0}) ×_{u(U)} ⋯ ×_{u(U)} u(U_{i_n})`. -/
noncomputable def cechProductMapOfFunctor (n : ℕ) (i : Fin (n + 1) → E.I₀) :
    (Over.post (X := X) u).obj (∏ᶜ fun a ↦ Over.mk (E.f (i a))) ⟶
      ∏ᶜ fun a ↦ Over.mk ((E.map u).f (i a)) :=
  cechProductMapAlong E (E.map u) (Over.post u) id (fun _ ↦ 𝟙 _) i

/-- If `u` preserves the iterated fibre product, then the morphism to the fibre product of the
images is an isomorphism. -/
theorem isIso_cechProductMapOfFunctor (n : ℕ) (i : Fin (n + 1) → E.I₀)
    [PreservesLimit (Discrete.functor fun a ↦ Over.mk (E.f (i a))) (Over.post (X := X) u)] :
    IsIso (cechProductMapOfFunctor u E n i) :=
  isIso_cechProductMapAlong E (E.map u) (Over.post u) id (fun _ ↦ 𝟙 _) i

/-- If `u` preserves the iterated fibre products of the family, then the Čech complex of `I` for
`{u(U_i) ⟶ u(U)}` is isomorphic to the Čech complex of `u ⋙ I` for `{U_i ⟶ U}`. -/
noncomputable def cechComplexIsoOfFunctor {A : Type u'} [Category.{v'} A] [Preadditive A]
    [HasProducts.{w} A] (I : Dᵒᵖ ⥤ A)
    (h : ∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), IsIso (cechProductMapOfFunctor u E n i)) :
    cechComplex (E.map u) I ≅ cechComplex E (u.op ⋙ I) :=
  sliceCechComplexIsoAlong E (E.map u) (Over.post u) id (fun _ ↦ 𝟙 _)
    ((Over.forget (u.obj X)).op ⋙ I) Function.bijective_id h

section Abelian

variable {A : Type u'} [Category.{v'} A] [Abelian A] [HasProducts.{w} A] (I : Dᵒᵖ ⥤ A)
  (h : ∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), IsIso (cechProductMapOfFunctor u E n i))

/-- If `u` preserves the iterated fibre products of the family, then the Čech cohomology of `I` for
`{u(U_i) ⟶ u(U)}` is isomorphic to the Čech cohomology of `u ⋙ I` for `{U_i ⟶ U}`. -/
noncomputable def cechCohomologyIsoOfFunctor (p : ℕ) :
    cechCohomology (E.map u) I p ≅ cechCohomology E (u.op ⋙ I) p :=
  (HomologicalComplex.homologyFunctor A (ComplexShape.up ℕ) p).mapIso
    (cechComplexIsoOfFunctor u E I h)

include h in
/-- If `u` preserves the iterated fibre products of the family and the Čech cohomology of `I` for
`{u(U_i) ⟶ u(U)}` vanishes in degree `p`, then so does that of `u ⋙ I` for `{U_i ⟶ U}`. -/
theorem cechCohomology_isZero_of_isZero_of_functor (p : ℕ)
    (hp : IsZero (cechCohomology (E.map u) I p)) : IsZero (cechCohomology E (u.op ⋙ I) p) :=
  hp.of_iso (cechCohomologyIsoOfFunctor u E I h p).symm

end Abelian

end DCAG.CechSite
