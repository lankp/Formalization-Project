/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackInvertible/RingedTopos.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensor
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModules
public import Preliminaries.Tags.StacksAttribute

/-!
# The pullback of an invertible module along a morphism of ringed topoi

Let `(f, f♯) : (Sh(C), O_C) ⟶ (Sh(D), O_D)` be a morphism of ringed topoi and let `L` be an
invertible sheaf of `O_D`-modules, that is, one whose tensor functor is an equivalence
(`DCAG.SheafOfModules.IsInvertible`, Tag 01CS). **Stacks 0B8P** says that the pullback `f^*L`
of Tag 03D6 part (2) is an invertible sheaf of `O_C`-modules.

The proof is the one in the Stacks Project, with the three inputs it names. Invertibility is
equivalent to the existence of a tensor inverse (`isInvertible_iff_exists_tensor_iso_unit`,
Tag 0B8K, the ringed-site form of the Tag 0B8N used by the source), so choose `N` with
`L ⊗_{O_D} N ≅ O_D`. Pullback commutes with the tensor product
(`DCAG.SheafOfModules.pullbackTensorIso`, Tag 03EL) and carries the structure sheaf to the
structure sheaf (`DCAG.Sheaves.RingedToposModules.pullbackModulesObjUnitIso`), so

`f^*L ⊗_{O_C} f^*N ≅ f^*(L ⊗_{O_D} N) ≅ f^*O_D ≅ O_C`,

and Tag 0B8K applies again, on `(Sh(C), O_C)` this time.

## Main definitions

There are no new definitions.

## Main results

* `DCAG.SheafOfModules.isInvertible_pullbackModules_obj`: **Stacks 0B8P**, the pullback of an
  invertible sheaf of modules along a morphism of ringed topoi is invertible. It is an instance,
  so invertibility of a pullback is found by instance search.

## Implementation notes

`pullbackModules` is constructed over the four-field
`DCAG.Sheaves.RingedToposModules.RingedToposHom`, which stores both forms of the structure map
at the `RingCat` level, while Tag 01D3 part (2) defines the two-field
`AlgebraicGeometry.RingedToposHom`. The two data are equivalent and
`AlgebraicGeometry.RingedToposHom.toRingedToposModulesHom` is the passage, so the second result
is the first read along that passage; both carry the tag.

The tensor product of Tag 03EL is spelled
`DCAG.SheafOfModules.Tensor.sheafTensor`, while Tag 0B8K is phrased with
`DCAG.SheafOfModules.tensorLeftFunctor` over
`DCAG.SheafOfModules.TensorSheafification.structureSheaf`. On objects the two agree by
definition, as `DCAG.SheafOfModules.TensorSheafification.tensorSheafBifunctor_obj_eq_tensorSheaf`
records, so no comparison isomorphism is inserted between them.

## References

* [Stacks Project, Tag 0B8P](https://stacks.math.columbia.edu/tag/0B8P)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.RingedToposModules

universe w w' v u v' u'

namespace DCAG.SheafOfModules

variable {X : AlgebraicGeometry.RingedTopos.{v, u, w}}
  {Y : AlgebraicGeometry.RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]

/-- **Stacks Project, Tag 0B8P.** The pullback of an invertible module along a morphism of
ringed topoi is invertible. -/
@[stacks 0B8P, instance]
theorem isInvertible_pullbackModules_obj (f : RingedToposHom X Y)
    (L : SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    [hL : IsInvertible Y.O.obj (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).property L] :
    IsInvertible X.O.obj (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property
      ((f.pullbackModules).obj L) := by
  obtain ⟨N, ⟨e⟩⟩ := (isInvertible_iff_exists_tensor_iso_unit
    (hO := (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).property) L).mp hL
  refine (isInvertible_iff_exists_tensor_iso_unit
    (hO := (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property)
    ((f.pullbackModules).obj L)).mpr ⟨(f.pullbackModules).obj N, ⟨?_⟩⟩
  exact ((pullbackTensorIso f).app (L, N)).symm ≪≫ (f.pullbackModules).mapIso e ≪≫
    (pullbackModulesObjUnitIso f).symm

end DCAG.SheafOfModules

end
