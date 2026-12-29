/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPower
public import Preliminaries.Tags.StacksAttribute

/-!
# Invertibility of the tensor powers of an invertible sheaf of modules

Let `O` be a sheaf of commutative rings on a site and let `L` be an invertible sheaf of
`O`-modules, in the sense of Tag 01CS.
`Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPower`
defines the integer tensor powers `L^{⊗ n}` and the successor comparison
`L^{⊗ n} ⊗_O L ≅ L^{⊗ (n + 1)}`. This file proves that every tensor power is again invertible,
and analyses the commutativity constraint which Tag 01CU asserts for the canonical multiplication
isomorphisms `L^{⊗ n} ⊗_O L^{⊗ m} ≅ L^{⊗ (n + m)}`.

## Main definitions

* `tensorSheafBraiding`: the braiding `M ⊗_O N ≅ N ⊗_O M` of the tensor product sheaf, namely
  the sheafification of the braiding of the underlying presheaves of modules.

## Main results

* `isInvertible_of_iso` and `isInvertible_of_tensor_isInvertible`: invertibility is an
  isomorphism invariant, and an invertible tensor factor may be cancelled.
* `isInvertible_tensorPower`: every integer tensor power of an invertible sheaf of modules is
  invertible.

## Implementation notes

Tag 01CU asserts that the multiplication isomorphisms satisfy "a commutativity and an
associativity constraint (formulation omitted)". The commutativity constraint is not a property
of the chosen multiplication: `tensorSheafBraiding_self_eq_refl_of_commutativity` shows that it
forces the braiding of `L^{⊗ n}` with itself to be the identity, so it is a property of `L`
alone. That property is true, but it is not a formal consequence of the symmetric monoidal
axioms — an invertible object of a general symmetric monoidal category satisfies only
`β ≫ β = 𝟙`, which is `braidingScalar_comp_self`, and the odd line in super vector spaces has
`β = -𝟙`. This file therefore isolates what is left as a single scalar identity: `braidingScalar`
is a square root of the identity in the endomorphism ring of the structure sheaf, and it is the
identity exactly when the commutativity constraint holds in degree `n`.

The input which proves `braidingScalar = 𝟙` is the rank-one local structure of an invertible
sheaf of modules, in trace form. On a covering where `L` admits a dual basis — sections
`x_i` of `L` and `y_i` of its inverse `N` with `∑ ψ(x_i ⊗ y_i) = 1`, which is Tag 0B8N (b) —
put `m_{ij} = ψ(x_j ⊗ y_i)`. The dual basis expansion `x = ∑ ψ(x ⊗ y_i) x_i` makes the matrix
`M = (m_{ij})` idempotent with trace `1`, and pairing `β = ε · 𝟙` against `φ_k = ψ(- ⊗ y_k)` in
both variables gives `m_{kj} m_{li} = ε · m_{ki} m_{lj}`; summing that over `k = i` and `l = j`
gives `ε = tr(M²) = tr(M) = 1`. The argument uses no localization, so it is available over an
arbitrary site, but it is not formalized here. The route through local triviality is not
available: an invertible sheaf of modules on a general site need not be locally trivial.

Invertibility is taken in the form of this repository's `DCAG.SheafOfModules.IsInvertible`
(Tag 01CS). The hypothesis `(tensorRightFunctor O hO L).IsEquivalence` under which the tensor
powers are defined is supplied from it by the instance `isEquivalence_tensorRightFunctor`, so the
two spellings of invertibility need not be reconciled by hand at each use.

The universes are those of `TensorPower`, and for the same reasons: the site `C : Type u` with
`Category.{v} C` is arbitrary, while the ring sheaf and the modules share the single universe
`w`, because Mathlib's monoidal structure on presheaves of modules is stated only in that form.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CT](https://stacks.math.columbia.edu/tag/01CT)
* [Stacks Project, Tag 0B8N](https://stacks.math.columbia.edu/tag/0B8N)
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe v u w

namespace DCAG.SheafOfModules

attribute [local instance] monoidalCategoryPresheafOfModules symmetricCategoryPresheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- Invertibility only depends on the isomorphism class of a sheaf of modules. -/
theorem isInvertible_of_iso {L L' : SheafOfModules.{w}
  (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)}
    (e : L ≅ L') [IsInvertible O hO L] : IsInvertible O hO L' := by
  let : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
        L).IsEquivalence :=
    tensorLeftFunctor_isEquivalence O hO L
  refine (isInvertible_iff_tensorLeftFunctor_isEquivalence O hO L').mpr ?_
  exact Functor.isEquivalence_of_iso
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).mapIso e)

/-- Cancellation of an invertible factor: if `M ⊗ L` is invertible and `L` is invertible, then
so is `M`. -/
theorem isInvertible_of_tensor_isInvertible
    {M L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)}
      [IsInvertible O hO L]
    (h : IsInvertible O hO ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj M)).obj L)) :
    IsInvertible O hO M := by
  have h1 : (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
        ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj M)).obj
          L))).IsEquivalence :=
    (isInvertible_iff_tensorLeftFunctor_isEquivalence O hO _).mp h
  have h2 : ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
        L)).asEquivalence.functor ⋙
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
        M)).IsEquivalence :=
    Functor.isEquivalence_of_iso (tensorLeftFunctorObjIso O hO M L)
  refine (isInvertible_iff_tensorLeftFunctor_isEquivalence O hO M).mpr ?_
  exact Functor.isEquivalence_of_iso
    ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
        L)).asEquivalence.invFunIdAssoc
          (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj M)))

/-- The tensor product sheaf of two invertible sheaves of modules is invertible. This is Tag
01CT (1), restated for `DCAG.SheafOfModules.Tensor.sheafTensor`; the tensor functor and the
tensor product sheaf agree by construction. -/
theorem isInvertible_tensorSheaf
    (M N : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    [IsInvertible O hO M] [IsInvertible O hO N] :
    IsInvertible O hO (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj M).obj N) :=
  tensorProduct_isInvertible O hO M N

/-- Cancellation of an invertible factor from a tensor product sheaf. -/
theorem isInvertible_of_tensorSheaf_isInvertible
    (M N : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
      [IsInvertible O hO N]
    (h : IsInvertible O hO (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj M).obj N)) :
      IsInvertible O hO M :=
  isInvertible_of_tensor_isInvertible O hO h

/-- The braiding of the tensor product sheaf: the sheafification of the braiding of the
underlying presheaves of modules. -/
noncomputable def tensorSheafBraiding
    (M N : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj M).obj N ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj N).obj M :=
  (DCAG.SheafOfModules.Tensor.sheafification
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).mapIso
      (braidingVal O hO N M)

/-- The underlying morphism of the braiding of the tensor product sheaf. -/
private theorem tensorSheafBraiding_hom
    (M N : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (tensorSheafBraiding O hO M N).hom =
      (DCAG.SheafOfModules.Tensor.sheafification
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).map
          (braidingVal O hO N M).hom :=
  rfl

/-- The braiding of the tensor product sheaf is a symmetry: braiding twice is the identity. -/
theorem tensorSheafBraiding_trans_self
    (M N : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    tensorSheafBraiding O hO M N ≪≫ tensorSheafBraiding O hO N M = Iso.refl _ := by
  refine Iso.ext ?_
  rw [Iso.trans_hom, tensorSheafBraiding_hom, tensorSheafBraiding_hom]
  exact (CategoryTheory.Functor.map_comp _ _ _).symm.trans
    ((congrArg _ (SymmetricCategory.symmetry M.val N.val)).trans
      (CategoryTheory.Functor.map_id _ _))

namespace TensorPower

variable (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))

/-- An invertible sheaf of modules in the sense of Tag 01CS satisfies the hypothesis under which
the tensor powers of Tag 01CU are defined: tensoring on the right by it is an equivalence. -/
instance isEquivalence_tensorRightFunctor [IsInvertible O hO L] :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
        L)).IsEquivalence :=
  (isEquivalence_tensorRightFunctor_iff O hO L).mpr
    (DCAG.SheafOfModules.tensorLeftFunctor_isEquivalence O hO L)

/-- **Every integer tensor power of an invertible sheaf of modules is invertible.** For
non-negative exponents this is Tag 01CT (1) and the successor comparison; for negative exponents
it is the same two inputs read backwards, cancelling the invertible factor `L`. -/
@[stacks 01CU "tensor powers are invertible", instance]
theorem isInvertible_tensorPower [IsInvertible O hO L] (n : ℤ) :
    IsInvertible O hO (tensorPower O hO L n) := by
  induction n using Int.induction_on with
  | zero => exact isInvertible_unit O hO
  | succ i ih =>
      have := ih
      have : IsInvertible O hO (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
          (tensorPower O hO L i)).obj L) :=
        isInvertible_tensorSheaf O hO _ L
      exact isInvertible_of_iso O hO (tensorPowerSuccIso O hO L i)
  | pred i ih =>
      have := ih
      refine isInvertible_of_tensorSheaf_isInvertible O hO _ L
        (isInvertible_of_iso O hO
          (tensorPowerSuccIso O hO L (-(i : ℤ) - 1) ≪≫
            tensorPowerReindex O hO L (by ring : -(i : ℤ) - 1 + 1 = -(i : ℤ))).symm)

end TensorPower

end DCAG.SheafOfModules

end
