/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DiagonalConormal/AffineDiagonal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.Kaehler.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The diagonal of a morphism of affine schemes

The diagonal of `Spec S ⟶ Spec R` is `Spec` of the multiplication map `S ⊗[R] S ⟶ S`, followed by
the isomorphism of `Spec (S ⊗[R] S)` with the fibre product. The ideal `I` of this closed immersion
is `KaehlerDifferential.ideal R S`, and the isomorphism of `I ⧸ I²` with `Ω[S⁄R]` sends the class of
`1 ⊗ b - b ⊗ 1` to `d b`.

## Main results

* `DCAG.DiagonalConormal.ker_lmulHom`: its ideal.
* `DCAG.DiagonalConormal.toCotangent_one_tmul_sub_tmul_one`: the class of `1 ⊗ b - b ⊗ 1` is `d b`.

## References

* [Stacks Project, Tag 08S2](https://stacks.math.columbia.edu/tag/08S2)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct TopologicalSpace

universe u

namespace DCAG.DiagonalConormal

/-! ### The multiplication map and its ideal -/

section Affine

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- The multiplication map `S ⊗[R] S ⟶ S`, `a ⊗ b ↦ a * b`, as a morphism of `CommRingCat`. -/
noncomputable abbrev lmulHom : CommRingCat.of (S ⊗[R] S) ⟶ CommRingCat.of S :=
  CommRingCat.ofHom (Algebra.TensorProduct.lmul' R (S := S)).toRingHom

/-- The multiplication map is surjective. -/
theorem surjective_lmulHom : Function.Surjective (ConcreteCategory.hom (lmulHom R S)) :=
  fun s => ⟨s ⊗ₜ[R] 1, by simp⟩

/-- `Spec` of the multiplication map is a closed immersion. -/
instance isClosedImmersion_specMap_lmulHom : IsClosedImmersion (Spec.map (lmulHom R S)) :=
  IsClosedImmersion.spec_of_surjective _ (surjective_lmulHom R S)

/-- The kernel of the multiplication map is `KaehlerDifferential.ideal`. -/
theorem ker_lmulHom :
    RingHom.ker (ConcreteCategory.hom (lmulHom R S)) = KaehlerDifferential.ideal R S :=
  rfl

/-- `1 ⊗ b - b ⊗ 1` lies in the ideal of the affine diagonal. -/
theorem one_tmul_sub_tmul_one_mem_ker (b : S) :
    (1 : S) ⊗ₜ[R] b - b ⊗ₜ[R] (1 : S) ∈ RingHom.ker (ConcreteCategory.hom (lmulHom R S)) :=
  KaehlerDifferential.one_smul_sub_smul_one_mem_ideal R b

/-- The class of `1 ⊗ b - b ⊗ 1` modulo the square of the kernel of the multiplication map is `d b`.
-/
theorem toCotangent_one_tmul_sub_tmul_one (b : S) :
    (RingHom.ker (ConcreteCategory.hom (lmulHom R S))).toCotangent
        ⟨(1 : S) ⊗ₜ[R] b - b ⊗ₜ[R] (1 : S), one_tmul_sub_tmul_one_mem_ker R S b⟩ =
      KaehlerDifferential.D R S b :=
  rfl

/-! ### The diagonal of a morphism of affine schemes -/

end Affine

end DCAG.DiagonalConormal

end
