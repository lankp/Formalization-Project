/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DualizingModuleOverField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStructureSheaf
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.NormalizedDualizingTransitivity
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall

/-!
# The dualizing module of a scheme of finite type over a field

Let `X` be an equidimensional scheme of finite type over a field `k` and `ω_X^•` its dualizing
complex normalized relative to `k[0]`. The dualizing module of `X` is `ω_X = H^{-dim(X)}(ω_X^•)`
([Stacks, Tag 0AWJ]). If `X` is separated over `k`, then `ω_X^• = f^! 𝒪_{Spec(k)}` for the
structure morphism `f : X ⟶ Spec(k)`.

## Main definitions

* `DCAG.Duality.upperShriekLocalIso`: the comparison `(p^!ω_S^•)|_U ≅ (U → S)^!ω_S^•` on an open
  subscheme `U` separated over the base.

## Main results

* `DCAG.Duality.restrictLocalIso_upperShriekLocalIso`: these comparisons are compatible with
  restriction to smaller opens ([Stacks, Tag 0ATY]).

## References

* [Stacks Project, Tag 0A9Y](https://stacks.math.columbia.edu/tag/0A9Y)
* [Stacks Project, Tag 0ATX](https://stacks.math.columbia.edu/tag/0ATX)
* [Stacks Project, Tag 0ATY](https://stacks.math.columbia.edu/tag/0ATY)
* [Stacks Project, Tag 0AU5](https://stacks.math.columbia.edu/tag/0AU5)
* [Stacks Project, Tag 0AUE](https://stacks.math.columbia.edu/tag/0AUE)
* [Stacks Project, Tag 0AWI](https://stacks.math.columbia.edu/tag/0AWI)
* [Stacks Project, Tag 0AWJ](https://stacks.math.columbia.edu/tag/0AWJ)
-/

@[expose] public noncomputable section

-- The locally small models of the derived categories, which are not global instances.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory

universe u v v' w

namespace DCAG.Duality

/-! ### The separated case: `ω_X^• = p^! ω_S^•` -/

section Separated

variable {𝒟 : Scheme.{u} → Type v} [∀ X : Scheme.{u}, Category.{v'} (𝒟 X)]
  (A : UpperShriek 𝒟) {X S : Scheme.{u}} {p : X ⟶ S}
  (hp : IsFiniteTypeOverNoetherian p) (hps : IsShriekable p) (ωS : 𝒟 S)

/-- The canonical comparison `(p^!ω_S^•)|_U ≅ (U → S)^!ω_S^•` on an open subscheme separated and
of finite type over the base: the comparison of [Stacks, Tag 0ATX] for the factorization
`U → X → S`. -/
def upperShriekLocalIso {U : X.Opens} (hU : IsShriekable (U.ι ≫ p)) :
    A.restrictTo hp U ((A.shriek p hps).obj ωS) ≅ A.localModel hU ωS :=
  ((A.factorIso rfl (hp.isShriekable_ι U) hps hU).app ωS).symm

/-- The comparisons of `DCAG.Duality.upperShriekLocalIso` restrict to one another: on a
smaller open `W ≤ U` the restriction of the comparison at `U` is the comparison at `W`. This is
one application of the coherence of [Stacks, Tag 0ATY]. -/
theorem restrictLocalIso_upperShriekLocalIso {W U : X.Opens} (hle : W ≤ U)
    (hU : IsShriekable (U.ι ≫ p)) :
    A.restrictLocalIso hp ωS ((A.shriek p hps).obj ωS) hle hU
        (upperShriekLocalIso A hp hps ωS hU) =
      upperShriekLocalIso A hp hps ωS (hp.isShriekable_le hle hU) := by
  have key := A.factorIso_assoc (X.homOfLE_ι hle) (rfl : U.ι ≫ p = U.ι ≫ p)
    (rfl : W.ι ≫ p = W.ι ≫ p)
    (show X.homOfLE hle ≫ U.ι ≫ p = W.ι ≫ p by rw [← Category.assoc, X.homOfLE_ι])
    (hp.isShriekable_homOfLE hle) (hp.isShriekable_ι U) hps (hp.isShriekable_ι W) hU
    (hp.isShriekable_le hle hU) ωS
  refine Iso.ext ((Iso.inv_eq_inv _ _).mp ?_)
  simp only [UpperShriek.restrictLocalIso, upperShriekLocalIso, Iso.trans_inv, Iso.symm_inv,
    Functor.mapIso_inv, Iso.app_hom, Iso.app_inv, Category.assoc]
  rw [← Category.assoc, key, Category.assoc, Iso.hom_inv_id_app]
  simp

end Separated

/-! ### The base `Spec(k)` -/

section Field

variable (k : Type u) [Field k]

/-- The spectrum of a field is a Noetherian scheme. -/
theorem isNoetherian_spec_of_field : AlgebraicGeometry.IsNoetherian (Spec (.of k)) :=
  AlgebraicGeometry.isNoetherian_Spec.mpr inferInstance

variable {k} {X : Scheme.{u}} (p : X ⟶ Spec (.of k))

/-- A scheme of finite type over a field is of finite type over a Noetherian base. -/
theorem isFiniteTypeOverNoetherian_of_field [LocallyOfFiniteType p] [QuasiCompact p] :
    IsFiniteTypeOverNoetherian p where
  base_noetherian := isNoetherian_spec_of_field k
  locallyOfFiniteType := inferInstance
  quasiCompact := inferInstance

/-- The structure morphism of a scheme separated and of finite type over a field admits an upper
shriek functor. -/
theorem isShriekable_of_field [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p] :
    IsShriekable p where
  target_noetherian := isNoetherian_spec_of_field k
  separatedFiniteType := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

end Field

end DCAG.Duality
