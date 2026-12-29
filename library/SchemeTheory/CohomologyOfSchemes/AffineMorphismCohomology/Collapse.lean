/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineMorphismCohomology/Collapse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.CompositeCollapse
public import Preliminaries.DerivedCategories.AffineMorphismCohomology.AcyclicQuasiIso
public import SchemeTheory.CohomologyOfSchemes.AffineMorphismCohomology.ResolutionDesc

/-!
# Collapse of the derived functor of a composite at an acyclic object, without preserved injectives

Let `G : 𝒞 ⥤ 𝒟` be additive and left exact, let `T : 𝒟 ⥤ ℰ` be additive and left exact, with
`𝒟` having enough injectives, and assume

* `G` carries injective objects to objects that are **right acyclic for `T`**, and
* the object `A` of `𝒞` is `G`-acyclic, i.e. `R ⁿ G (A) = 0` for `n > 0`.

Then the right derived functors of the composite collapse: `R ⁿ (G ⋙ T) (A) ≅ R ⁿ T (G A)`, the
isomorphism is computed by any augmentation-preserving comparison of `G` applied to an injective
resolution of `A` with an injective resolution of `G A`, in degree zero it intertwines the two
canonical maps to the zeroth right derived functors, and it is natural in `A` over any class of
`G`-acyclic objects.

`DCAG.RightDerivedComp` already proves all of this under the **stronger** hypothesis that `G`
preserves injective objects; there, `G` applied to an injective resolution *is* an injective
resolution, so Mathlib's `CategoryTheory.InjectiveResolution.isoRightDerivedObj` applies to it
directly. That hypothesis is false for the pushforward of sheaves of modules, which is why
[Stacks, Tag 089W] is not a corollary of that file. What survives is that `G` applied to an
injective resolution is an *exact* resolution whose terms are `T`-acyclic
(`DCAG.RightDerivedComp.quasiIso_mapι` needs only left exactness of `G` and acyclicity of `A`),
and that is enough:

* `DCAG.AcyclicQuasiIso.isIso_homologyMap_map` makes the comparison with an injective
  resolution of `G A` invertible on homology, which replaces `isoRightDerivedObj` on that side;
* `DCAG.ResolutionDesc.desc` constructs such a comparison and
  `DCAG.ResolutionDesc.homologyMap_map_eq` says that any two of them agree on homology, which
  replaces `CategoryTheory.InjectiveResolution.isoRightDerivedObj_hom_naturality` on that side.

## Main definitions

* `DCAG.AcyclicCollapse.canonicalDesc`: the comparison of `G` applied to the chosen injective
  resolution of `A` with the chosen injective resolution of `G A`.
* `DCAG.AcyclicCollapse.objIso`: the collapse isomorphism `R ⁿ (G ⋙ T) (A) ≅ R ⁿ T (G A)`.

## Implementation notes

The `T`-acyclicity of the terms of `G` applied to an injective resolution is
`rightAcyclic_mapCocomplex_X`, which is the hypothesis `hacyc` read at `I.cocomplex.X n`; the
terms of an injective resolution of `G A` are `T`-acyclic because injective objects are acyclic
for every additive functor (`DCAG.Cohomology.Leray.rightAcyclic_of_injective`).

`objIso_hom_eq` is proved by comparing `(I, J, φ)` with the chosen data through two descents of
identity morphisms: `CategoryTheory.InjectiveResolution.isoRightDerivedObj_hom_naturality` moves
the `𝒞`-side resolution and `isoRightDerivedObj_inv_naturality` the `𝒟`-side one, after which
the two remaining comparisons `G I ⟶ J₀` have the same degree-zero augmentation and
`DCAG.ResolutionDesc.homologyMap_map_eq` identifies them. The same two moves prove naturality.

## References

* [Stacks Project, Tag 015D](https://stacks.math.columbia.edu/tag/015D)
* [Stacks Project, Tag 089W](https://stacks.math.columbia.edu/tag/089W)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open DCAG.RightDerivedComp

namespace DCAG.AcyclicCollapse

universe v v' v'' u u' u''

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C : Type u} {D : Type u'} {E : Type u''}
  [Category.{v} C] [Category.{v'} D] [Category.{v''} E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory.{max u' v'} D] [HasDerivedCategory.{max u'' v''} E]
  [EnoughInjectives C] [EnoughInjectives D]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
  (T : D ⥤ E) [T.Additive] [PreservesFiniteLimits T]
  (hacyc : ∀ I : C, Injective I → T.rightAcyclic (G.obj I))

/-! ### The two families of right acyclic terms -/

omit [EnoughInjectives C] [PreservesFiniteLimits G] [PreservesFiniteLimits T] in
include hacyc in
/-- `G` applied to an injective resolution has `T`-acyclic terms: that is the hypothesis
`hacyc`, read at each term. -/
theorem rightAcyclic_mapCocomplex_X {A : C} (I : InjectiveResolution A) (n : ℕ) :
    T.rightAcyclic ((mapCocomplex G I).X n) :=
  hacyc _ (I.injective n)

omit [EnoughInjectives C] [PreservesFiniteLimits G] [PreservesFiniteLimits T] in
/-- An injective resolution has `T`-acyclic terms, because injective objects are right acyclic
for every additive functor. -/
theorem rightAcyclic_cocomplex_X {B : D} (J : InjectiveResolution B) (n : ℕ) :
    T.rightAcyclic (J.cocomplex.X n) :=
  DCAG.Cohomology.Leray.rightAcyclic_of_injective T _ (J.injective n)

/-! ### The comparison is a quasi-isomorphism, and invertible on homology after `T` -/

variable {A : C} (hA : ∀ n, 0 < n → IsZero ((G.rightDerived n).obj A))

omit [HasDerivedCategory D] [EnoughInjectives C] [EnoughInjectives D] [PreservesFiniteLimits G]
  [PreservesFiniteLimits T] in
/-- The augmentation condition, rewritten with the augmentation
`DCAG.RightDerivedComp.mapι` of `G` applied to the resolution. -/
theorem mapι_f_zero_comp (I : InjectiveResolution A) (J : InjectiveResolution (G.obj A))
    (φ : mapCocomplex G I ⟶ J.cocomplex)
    (hφ : G.map (I.ι.f 0) ≫ φ.f 0 = J.ι.f 0) :
    (mapι G I).f 0 ≫ φ.f 0 = J.ι.f 0 :=
  (congrArg (· ≫ φ.f 0) (mapι_f_zero G I)).trans hφ

omit [HasDerivedCategory D] [EnoughInjectives D] in
include hA in
/-- An augmentation-preserving comparison of `G` applied to an injective resolution of a
`G`-acyclic object with an injective resolution of its image is a quasi-isomorphism: both
augmentations are, by `DCAG.RightDerivedComp.quasiIso_mapι`. -/
theorem quasiIso_comparison (I : InjectiveResolution A) (J : InjectiveResolution (G.obj A))
    (φ : mapCocomplex G I ⟶ J.cocomplex)
    (hφ : G.map (I.ι.f 0) ≫ φ.f 0 = J.ι.f 0) : QuasiIso φ := by
  have hι : QuasiIso (mapι G I) := quasiIso_mapι G I hA
  have key : mapι G I ≫ φ = J.ι := by
    refine HomologicalComplex.hom_ext _ _ fun i => ?_
    match i with
    | 0 =>
      exact (HomologicalComplex.comp_f _ _ 0).trans (mapι_f_zero_comp G I J φ hφ)
    | (i + 1) =>
      exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 (G.obj A) (i + 1)
        (by simp)).eq_of_src _ _
  have : QuasiIso (mapι G I ≫ φ) := by
    rw [key]
    infer_instance
  exact quasiIso_of_comp_left (mapι G I) φ

include hacyc hA in
/-- **`T` applied termwise to such a comparison is invertible on homology in every degree.**
This is what replaces the fact that `G` applied to an injective resolution is itself an
injective resolution. -/
theorem isIso_homologyMap_map (I : InjectiveResolution A) (J : InjectiveResolution (G.obj A))
    (φ : mapCocomplex G I ⟶ J.cocomplex)
    (hφ : G.map (I.ι.f 0) ≫ φ.f 0 = J.ι.f 0) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      ((T.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) n) :=
  have := quasiIso_comparison G hA I J φ hφ
  DCAG.AcyclicQuasiIso.isIso_homologyMap_map T φ
    (rightAcyclic_mapCocomplex_X G T hacyc I) (rightAcyclic_cocomplex_X T J) n

/-! ### The collapse isomorphism -/

include hA in
/-- The chosen comparison: `G` applied to the chosen injective resolution of `A` is an exact
resolution of `G A`, so `DCAG.ResolutionDesc.desc` compares it with the chosen injective
resolution of `G A`. -/
noncomputable def canonicalDesc :
    mapCocomplex G (injectiveResolution A) ⟶ (injectiveResolution (G.obj A)).cocomplex :=
  have := quasiIso_mapι G (injectiveResolution A) hA
  DCAG.ResolutionDesc.desc (mapι G (injectiveResolution A)) (injectiveResolution (G.obj A))

omit [HasDerivedCategory D] in
include hA in
/-- The degree-zero component of `canonicalDesc` is compatible with the augmentations: composing
it with the degree-zero component of `mapι` gives the augmentation of the chosen injective
resolution of `G A`. -/
theorem mapι_f_zero_comp_canonicalDesc :
    (mapι G (injectiveResolution A)).f 0 ≫ (canonicalDesc G hA).f 0 =
      (injectiveResolution (G.obj A)).ι.f 0 :=
  have := quasiIso_mapι G (injectiveResolution A) hA
  DCAG.ResolutionDesc.f_zero_comp_desc_f_zero (mapι G (injectiveResolution A))
    (injectiveResolution (G.obj A))

omit [HasDerivedCategory D] in
include hA in
/-- `canonicalDesc` preserves augmentations: `G` applied to the augmentation of the chosen
injective resolution of `A`, followed by the degree-zero component of `canonicalDesc`, is the
augmentation of the chosen injective resolution of `G A`. -/
theorem canonicalDesc_comm :
    G.map ((injectiveResolution A).ι.f 0) ≫ (canonicalDesc G hA).f 0 =
      (injectiveResolution (G.obj A)).ι.f 0 :=
  (congrArg (· ≫ (canonicalDesc G hA).f 0) (mapι_f_zero G (injectiveResolution A)).symm).trans
    (mapι_f_zero_comp_canonicalDesc G hA)

include hacyc hA in
/-- **The collapse isomorphism `R ⁿ (G ⋙ T) (A) ≅ R ⁿ T (G A)`.** -/
noncomputable def objIso (n : ℕ) :
    ((G ⋙ T).rightDerived n).obj A ≅ (T.rightDerived n).obj (G.obj A) :=
  (injectiveResolution A).isoRightDerivedObj (G ⋙ T) n ≪≫
    @asIso _ _ _ _ _ (isIso_homologyMap_map G T hacyc hA (injectiveResolution A)
      (injectiveResolution (G.obj A)) (canonicalDesc G hA) (canonicalDesc_comm G hA) n) ≪≫
    ((injectiveResolution (G.obj A)).isoRightDerivedObj T n).symm

end DCAG.AcyclicCollapse

end
