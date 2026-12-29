/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistFunctor/TensorExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPower
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPreservesColimits

/-!
# Exactness of tensoring a sheaf of modules with a fixed sheaf of modules

Let `𝒪` be a sheaf of commutative rings on a site `(C, J)` and let `L` be a sheaf of
`𝒪`-modules. Tensoring with `L` is the endofunctor

`(DCAG.SheafOfModules.Tensor.sheafTensor 𝒪).flip.obj L : ℱ ↦ (ℱ ⊗_p L)^#`

of sheaves of `𝒪`-modules, the canonical sheaf tensor bifunctor evaluated at `L` in its second
variable. This file records its exactness properties.

Unconditionally the functor is *right* exact: it is additive, hence preserves zero morphisms,
and it preserves all colimits, hence every finite colimit. It need not preserve monomorphisms,
so the short-exactness statement is given in three forms of decreasing generality: from
`PreservesMonomorphisms` (flatness of `L`, [Stacks, Tag 05ND]), from the tensor functor being
an equivalence, and from `L` being invertible ([Stacks, Tag 01CS]).

## Main results

* `DCAG.ProjTwistFunctor.additive_tensorRightFunctor`: tensoring with `L` is additive. This
  is an instance, so `CategoryTheory.Functor.PreservesZeroMorphisms`, and therefore
  `CategoryTheory.ShortComplex.map` applied to the functor, is available with no hypothesis
  on `L`.
* `DCAG.ProjTwistFunctor.shortExact_map_tensorRightFunctor`: the same from the tensor
  functor being an equivalence.

## Implementation notes

Additivity is checked on morphisms: `DCAG.SheafOfModules.Tensor.sheafTensor_map_app` writes
the functor on a morphism `f` as the sealed sheafification
`DCAG.SheafOfModules.Tensor.sheafification` of `PresheafOfModules.tensorHom f.val (𝟙 L.val)`,
which is additive in `f` by `PresheafOfModules.tensorHom_add_left`, and the sealed
sheafification is additive as a left adjoint
(`DCAG.SheafOfModules.Tensor.sheafificationAdjunction`).

The sheaf `L` tensored with is typed over
`DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪`, while the canonical
bifunctor is typed over `DCAG.SheafOfModules.Tensor.ringSheaf ⟨𝒪, _⟩`; the two are equal by
unfolding but not syntactically, and instance search does not unfold the ordinary definition
`DCAG.SheafOfModules.Tensor.ringSheaf`. `CategoryTheory.ShortComplex.map` takes its source
category from the short complex, so the additivity instance and every short complex below are
stated over `SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf ⟨𝒪, _⟩)`, the category the
canonical bifunctor acts on, and the zero-morphism instance `ShortComplex.map` asks for is then
found directly.

Right exactness is `DCAG.SheafOfModules.TensorColimits.tensorLeft_preservesColimits`
([Stacks, Tag 05NB]) transported along the braiding
`DCAG.SheafOfModules.TensorPower.tensorLeftIsoTensorRight`. That statement is for
`R : Sheaf J CommRingCat`, so the right-exactness section takes a sheaf of commutative rings,
while the additivity section needs only the presheaf `𝒪` and the sheaf condition on its
composite with `forget₂ CommRingCat RingCat`.

No tag attribute is attached: Tag 05NB and Tag 05ND are stated elsewhere, and the exactness
statements here are a consequence rather than the statement of any tag.

## References

* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 05NB](https://stacks.math.columbia.edu/tag/05NB)
* [Stacks Project, Tag 05ND](https://stacks.math.columbia.edu/tag/05ND)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u w

namespace DCAG.ProjTwistFunctor

section Additive

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- **Tensoring with a fixed sheaf of modules is additive.** -/
instance additive_tensorRightFunctor
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    Functor.Additive
      (C := SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩))
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
          L) where
  map_add {_ _} f g :=
    have := Adjunction.left_adjoint_additive (DCAG.SheafOfModules.Tensor.sheafificationAdjunction
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩)
    (congrArg (DCAG.SheafOfModules.Tensor.sheafification _).map
      (PresheafOfModules.tensorHom_add_left f.val g.val (𝟙 L.val))).trans
      (Functor.map_add _)

/-- If tensoring with `L` is an equivalence, it carries short exact sequences to short exact
sequences. By `DCAG.ProjTwistFunctor.isEquivalence_tensorRightFunctor_of_isInvertible` this
holds for an invertible `L`. -/
theorem shortExact_map_tensorRightFunctor
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    [(((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
        L)).IsEquivalence]
    {S : ShortComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩))}
    (hS : S.ShortExact) :
    (S.map (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
        L))).ShortExact :=
  hS.map_of_exact _

end Additive

end DCAG.ProjTwistFunctor

end
