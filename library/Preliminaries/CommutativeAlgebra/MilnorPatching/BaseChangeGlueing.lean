/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/MilnorPatching/BaseChangeGlueing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.RingTheory.IsTensorProduct
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Gluing modules along a fibre product of rings

Let `B' = B ×_A A'` with `A' → A` surjective, and `M = N ×_K N'` the fibre product of a `B`-module
and an `A'`-module with the same base change `K` to `A`. Then `N` and `N'` are the base changes of
`M`, and `M` is flat if `N` and `N'` are. The same holds after a base change `B' → D'`.

## Main definitions

* `MilnorPatching.liftAlong`: the map `S ⊗_R M → N`, `s ⊗ m ↦ s • f m`, of a semilinear map `f`.
* `MilnorPatching.IsBaseChangeAlong`: this map is bijective.

## References

* [Stacks Project, Tag 07RU](https://stacks.math.columbia.edu/tag/07RU)
* [Stacks Project, Tag 0D2I](https://stacks.math.columbia.edu/tag/0D2I)
* [Stacks Project, Tag 08IG](https://stacks.math.columbia.edu/tag/08IG)
* [Stacks Project, Tag 08KJ](https://stacks.math.columbia.edu/tag/08KJ)
* [Stacks Project, Tag 08KK](https://stacks.math.columbia.edu/tag/08KK)
* [Stacks Project, Tag 08KM](https://stacks.math.columbia.edu/tag/08KM)
* [Stacks Project, Tag 07RW](https://stacks.math.columbia.edu/tag/07RW)
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe u

namespace MilnorPatching

section BaseChangeAlong

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
  {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

/-- A `φ`-semilinear map read as an `R`-linear map, `N` carrying the `R`-module structure
obtained by restricting scalars along `φ`. -/
@[ega "II 1.7.2" "partial"]
def semilinearToLinear (f : M →ₛₗ[φ] N) :
    letI : Module R N := Module.compHom N φ
    M →ₗ[R] N :=
  letI : Module R N := Module.compHom N φ
  { toFun := f
    map_add' := f.map_add
    map_smul' := fun r m ↦ f.map_smulₛₗ r m }

/-- The `S`-linear map `S ⊗_R M ⟶ N`, `s ⊗ m ↦ s • f m`, of a `φ`-semilinear map. -/
def liftAlong (f : M →ₛₗ[φ] N) :
    letI := φ.toAlgebra
    S ⊗[R] M →ₗ[S] N :=
  letI := φ.toAlgebra
  letI : Module R N := Module.compHom N φ
  haveI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  (semilinearToLinear φ f).liftBaseChange S

/-- `liftAlong φ f` sends `s ⊗ m` to `s • f m`. -/
theorem liftAlong_tmul (f : M →ₛₗ[φ] N) (s : S) (m : M) :
    letI := φ.toAlgebra
    liftAlong φ f (s ⊗ₜ m) = s • f m := rfl

/-- `liftAlong φ f` sends `1 ⊗ m` to `f m`. -/
theorem liftAlong_one_tmul (f : M →ₛₗ[φ] N) (m : M) :
    letI := φ.toAlgebra
    liftAlong φ f (1 ⊗ₜ m) = f m := by
  let := φ.toAlgebra
  exact (liftAlong_tmul φ f 1 m).trans (one_smul S (f m))

/-- `f` exhibits `N` as the base change of `M` along `φ`: the `S`-linear map `S ⊗_R M ⟶ N`,
`s ⊗ m ↦ s • f m`, is bijective. -/
abbrev IsBaseChangeAlong (f : M →ₛₗ[φ] N) : Prop :=
  Function.Bijective (liftAlong φ f)

variable {φ}

/-- A base change along `φ` is Mathlib's `IsBaseChange` for the algebra structure of `φ`. -/
theorem isBaseChangeAlong_iff_isBaseChange (f : M →ₛₗ[φ] N) :
    IsBaseChangeAlong φ f ↔
      letI := φ.toAlgebra
      letI : Module R N := Module.compHom N φ
      haveI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
      IsBaseChange S (semilinearToLinear φ f) := by
  let := φ.toAlgebra
  let : Module R N := Module.compHom N φ
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  refine ⟨fun h ↦ IsBaseChange.of_equiv (LinearEquiv.ofBijective _ h)
    fun m ↦ liftAlong_one_tmul φ f m, fun h ↦ ?_⟩
  have e : liftAlong φ f = h.equiv.toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun s m ↦ ?_
    rfl
  change Function.Bijective (liftAlong φ f)
  rw [e]
  exact h.equiv.bijective

/-- Post-composing `liftAlong φ f` with an `S`-linear `g` gives `liftAlong φ f'` when
`g ∘ f = f'`. -/
private theorem comp_liftAlong_eq {f : M →ₛₗ[φ] N} {N' : Type u} [AddCommGroup N'] [Module S N']
    {f' : M →ₛₗ[φ] N'} (g : N →ₗ[S] N') (hg : ∀ m, g (f m) = f' m) :
    letI := φ.toAlgebra
    ⇑g ∘ liftAlong φ f = liftAlong φ f' := by
  let := φ.toAlgebra
  refine funext fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | tmul s m =>
    change g (s • f m) = s • f' m
    rw [map_smul, hg]
  | add x y hx hy => simp only [Function.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]

/-- A linear map between two base changes of the same module, compatible with the two
structure maps, is bijective. -/
theorem IsBaseChangeAlong.bijective_of_comp {f : M →ₛₗ[φ] N} (hf : IsBaseChangeAlong φ f)
    {N' : Type u} [AddCommGroup N'] [Module S N'] {f' : M →ₛₗ[φ] N'}
    (hf' : IsBaseChangeAlong φ f') (g : N →ₗ[S] N') (hg : ∀ m, g (f m) = f' m) :
    Function.Bijective g :=
  (Function.Bijective.of_comp_iff (⇑g) hf).1 (comp_liftAlong_eq g hg ▸ hf')

end BaseChangeAlong

end MilnorPatching
