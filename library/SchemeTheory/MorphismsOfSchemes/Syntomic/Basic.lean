/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Syntomic/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.RingHomPropertyCovers
public import SchemeTheory.MorphismsOfSchemes.Syntomic.RingHomProperty
public import Mathlib.Data.List.TFAE

/-!
# Characterizations of syntomic morphisms

* `AlgebraicGeometry.syntomic_tfae`: a morphism is syntomic if and only if it is so on all affine
  opens, or on open or affine open coverings.

## References

* [Stacks Project, Tag 01UD](https://stacks.math.columbia.edu/tag/01UD)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry


/-- **Stacks 01UD.** For a morphism `f : X ⟶ S` the following are equivalent:
1. `f` is syntomic;
2. for all affine opens `U` of `X` and `V` of `S` with `f(U) ⊆ V`, the ring map `Γ(S, V) → Γ(X, U)`
is syntomic;
3. there are an open covering `V j` of `S` and open coverings `U i` of the preimages `f⁻¹(V j)` such
that all `U i ⟶ V j` are syntomic;
4. there are such coverings by affine opens with syntomic ring maps. -/
@[stacks 01UD "syntomic characterization"]
theorem syntomic_tfae {X S : Scheme.{u}} (f : X ⟶ S) :
    List.TFAE [
      Syntomic f,
      ∀ (U : X.Opens) (_ : IsAffineOpen U) (V : S.Opens) (_ : IsAffineOpen V)
        (hUV : U ≤ f ⁻¹ᵁ V),
        letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
        Algebra.Syntomic Γ(S, V) Γ(X, U),
      ∃ (J : Type u) (V : J → S.Opens),
        IsOpenCover V ∧
          ∀ j, ∃ (I : Type u) (U : I → X.Opens)
            (hU : (⨆ i, U i) = f ⁻¹ᵁ V j),
            ∀ i, Syntomic (f.resLE (V j) (U i) ((le_iSup U i).trans hU.le)),
      ∃ (J : Type u) (V : J → S.Opens),
        IsOpenCover V ∧
          (∀ j, IsAffineOpen (V j)) ∧
          ∀ j, ∃ (I : Type u) (U : I → X.Opens)
            (hU : (⨆ i, U i) = f ⁻¹ᵁ V j),
            (∀ i, IsAffineOpen (U i)) ∧
              ∀ i,
                let hUV : U i ≤ f ⁻¹ᵁ V j := (le_iSup U i).trans hU.le
                letI : Algebra Γ(S, V j) Γ(X, U i) := (f.appLE (V j) (U i) hUV).hom.toAlgebra
                Algebra.Syntomic Γ(S, V j) Γ(X, U i)] := by
  simpa only [RingHom.syntomic_iff] using
    HasRingHomProperty.tfae_appLE @Syntomic RingHom.Syntomic f

end AlgebraicGeometry
