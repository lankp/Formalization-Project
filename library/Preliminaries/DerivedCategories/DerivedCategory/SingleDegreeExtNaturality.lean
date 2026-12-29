/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/SingleDegreeExtNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Naturality of the identification of single-degree morphisms with `Ext`-groups

`DerivedCategory.singleHomEquivExt` identifies `Hom_{D(𝒜)}(A[p], B[q])` with `Ext^i_𝒜(A, B)`,
where `q + i = p`. It is a bijection of `Hom`-sets only; this file supplies the two
compatibilities that an application of it to the dévissage of [Stacks, Tag 0G2H] needs.

## Naturality in the source

Precomposing with `(singleFunctor 𝒜 p).map a` for `a : A' ⟶ A` corresponds to Yoneda composition
with `CategoryTheory.Abelian.Ext.mk₀ a`
(`DerivedCategory.singleHomEquivExt_singleFunctor_map_comp`). This is the compatibility with the
transition maps of an inverse system in the source variable, which is what the tag's source
system `n ↦ 𝓘^n𝓕` reduces to.

Everything is read off `DerivedCategory.singleHomEquivExt_symm_apply`, which writes out the
morphism attached to an `Ext`-class: the identification is conjugation by
`CategoryTheory.SingleFunctors.shiftIso`, so naturality in the source is the naturality of
`shiftIso`, and the `Ext`-side statement is `CategoryTheory.ShiftedHom.mk₀_comp`.

## Compatibility with an exact functor

For an exact `Φ : 𝒜 ⥤ ℬ` the identification intertwines `Φ.mapDerivedCategory` on morphisms with
`CategoryTheory.Abelian.Ext.mapExactFunctor` on `Ext`-classes
(`CategoryTheory.Functor.singleHomEquivExt_mapSingleFunctorIso_conj`). This is the compatibility
with restriction along an open immersion, which in the situation of the tag is
`DCAG.AlgebraicGeometry.IdealPowerColimit.extRestrict`.

The source and target of a morphism have to be transported along a comparison
`Φ(A[p]) ≅ Φ(A)[p]`, and the one used here is **not**
`CategoryTheory.Functor.mapDerivedCategorySingleFunctor p`: Mathlib provides no compatibility of
that family with the shift — that would be the assertion that it is a morphism of
`CategoryTheory.SingleFunctors`, for which neither a `precomp` on `SingleFunctors` nor a
shift-compatibility of `HomologicalComplex.singleMapHomologicalComplex` exists. Instead
`CategoryTheory.Functor.mapSingleFunctorIso` is built **through degree zero**, as

`Φ(A[p]) ≅ Φ((A[0])⟦-p⟧) ≅ (Φ(A[0]))⟦-p⟧ ≅ (Φ(A)[0])⟦-p⟧ ≅ Φ(A)[p]`,

using only `mapDerivedCategorySingleFunctor 0` — which is the degree
`CategoryTheory.Abelian.Ext.mapExactFunctor_hom` is stated at — together with
`CategoryTheory.Functor.commShiftIso`. Its compatibility with the shift is then nothing but the
splitting of a commutation isomorphism in a degree `c = a + b`,
`CategoryTheory.Functor.commShiftIso_inv_app_map_shiftFunctorAdd'_inv_app`.

## References

* [Stacks Project, Tag 0G2H](https://stacks.math.columbia.edu/tag/0G2H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w w' t t' v u v' u'

namespace CategoryTheory.Functor

section CommShift

variable {M : Type*} [AddMonoid M] {𝒞 : Type u} [Category.{v} 𝒞] {𝒟 : Type u'} [Category.{v'} 𝒟]
  [HasShift 𝒞 M] [HasShift 𝒟 M]

/-- Splitting a commutation isomorphism of a functor with the shift by `c = a + b` into the
commutation isomorphisms in the degrees `a` and `b`, in the shape the identification of
single-degree morphisms with `Ext`-groups consumes. -/
public lemma commShiftIso_inv_app_map_shiftFunctorAdd'_inv_app (R : 𝒞 ⥤ 𝒟) [R.CommShift M]
    {a b c : M} (h : a + b = c) (Y : 𝒞) :
    (R.commShiftIso b).inv.app (Y⟦a⟧) ≫
        R.map ((shiftFunctorAdd' 𝒞 a b c h).inv.app Y) ≫ (R.commShiftIso c).hom.app Y =
      ((R.commShiftIso a).hom.app Y)⟦b⟧' ≫ (shiftFunctorAdd' 𝒟 a b c h).inv.app (R.obj Y) := by
  have hadd := NatTrans.congr_app (congr_arg Iso.hom (R.commShiftIso_add' h)) Y
  simp only [CommShift.isoAdd'_hom_app] at hadd
  rw [hadd, ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  simp

end CommShift

end CategoryTheory.Functor

end
