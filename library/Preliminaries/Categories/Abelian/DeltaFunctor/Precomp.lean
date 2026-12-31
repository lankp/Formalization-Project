/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Abelian/DeltaFunctor/Precomp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable

/-!
# The composite of an exact functor with a cohomological δ-functor

Let `F` be a cohomological δ-functor from `A` to `B` and let `Ψ : A' ⥤ A` be an exact functor of
abelian categories. Then the functors `Ψ ⋙ Fⁿ` form a δ-functor, whose connecting morphism at a
short exact sequence `S` is that of `F` at `Ψ(S)`.

## Main definitions

* `CategoryTheory.DeltaFunctor.mapShortComplexHom`: the image of a morphism of short complexes under
  a functor
* `CategoryTheory.DeltaFunctor.precomp`: the δ-functor `n ↦ Ψ ⋙ Fⁿ`

## References

* [Stacks Project, Tag 010Q](https://stacks.math.columbia.edu/tag/010Q)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v₁ u₁ v₂ u₂ v₃ u₃

namespace CategoryTheory.DeltaFunctor

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]
  {A' : Type u₃} [Category.{v₃} A'] [Abelian A']

/-- The image of a morphism of short complexes under a functor. -/
@[simps]
def mapShortComplexHom (Ψ : A' ⥤ A) [Ψ.Additive] {S T : ShortComplex A'} (φ : S ⟶ T) :
    S.map Ψ ⟶ T.map Ψ where
  τ₁ := Ψ.map φ.τ₁
  τ₂ := Ψ.map φ.τ₂
  τ₃ := Ψ.map φ.τ₃
  comm₁₂ := (Ψ.map_comp φ.τ₁ T.f).symm.trans
    ((congrArg Ψ.map φ.comm₁₂).trans (Ψ.map_comp S.f φ.τ₂))
  comm₂₃ := (Ψ.map_comp φ.τ₂ T.g).symm.trans
    ((congrArg Ψ.map φ.comm₂₃).trans (Ψ.map_comp S.g φ.τ₃))

variable (F : DeltaFunctor A B) (Ψ : A' ⥤ A) [Ψ.Additive]
  [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ]

/-- The cohomological δ-functor `n ↦ Ψ ⋙ Fⁿ` of a δ-functor `F` and an exact functor `Ψ`. Its
connecting morphism at `S` is that of `F` at `Ψ(S)`. -/
def precomp : DeltaFunctor A' B where
  functor n := Ψ ⋙ F.functor n
  additive _ := inferInstance
  δ hS n := F.δ (hS.map_of_exact Ψ) n
  map_g_δ hS n := F.map_g_δ (hS.map_of_exact Ψ) n
  δ_map_f hS n := F.δ_map_f (hS.map_of_exact Ψ) n
  mono_map_f hS := F.mono_map_f (hS.map_of_exact Ψ)
  exact_map hS n := F.exact_map (hS.map_of_exact Ψ) n
  exact_δ₁ hS n := F.exact_δ₁ (hS.map_of_exact Ψ) n
  exact_δ₂ hS n := F.exact_δ₂ (hS.map_of_exact Ψ) n
  δ_naturality hS hT φ n :=
    F.δ_naturality (hS.map_of_exact Ψ) (hT.map_of_exact Ψ) (mapShortComplexHom Ψ φ) n

/-- The component functors of the precomposed δ-functor. -/
@[simp]
theorem precomp_functor (n : ℕ) : (F.precomp Ψ).functor n = Ψ ⋙ F.functor n := rfl

/-- The connecting morphism of the precomposed δ-functor is the connecting morphism of the
original one at the image short exact sequence. -/
@[simp]
theorem precomp_δ {S : ShortComplex A'} (hS : S.ShortExact) (n : ℕ) :
    (F.precomp Ψ).δ hS n = F.δ (hS.map_of_exact Ψ) n := rfl

/-- **The precomposition of an effaceable δ-functor with an exact functor is effaceable**, as soon
as the effacing monomorphisms are available in the source of the exact functor: if every object
`X` of `A'` admits a monomorphism into an object `E` with `Fⁿ⁺¹(Ψ E) = 0` for every `n`, then
`Ψ ⋙ F` is effaceable, hence universal by Stacks 010T.

This is the shape in which the effaceability input of the degree induction of Stacks 0A37 arrives:
a monomorphism of a system into a stagewise injective one, together with the vanishing of the
positive-degree cohomology of the latter. -/
theorem Effaceable.precomp
    (heff : ∀ X : A', ∃ (E : A') (ι : X ⟶ E), Mono ι ∧
      ∀ n : ℕ, IsZero ((F.functor (n + 1)).obj (Ψ.obj E))) :
    (F.precomp Ψ).Effaceable where
  nonempty X n := by
    obtain ⟨E, ι, hι, hz⟩ := heff X
    exact ⟨{ I := E, ι := ι, mono := hι, map_ι := (hz n).eq_of_tgt _ _ }⟩

end CategoryTheory.DeltaFunctor

end
