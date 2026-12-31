/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalSpace/CompletionGluing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.ClosedImmersionFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiLocallyQuasiSeparatedTfae

/-!
# The étale covering of a coproduct of algebraic spaces

If a coproduct of algebraic spaces is an algebraic space, the inclusions of its summands are an
étale covering ([Stacks, Tag 0F15]).

## Main results

* `AlgebraicGeometry.Space.isEtaleCovering_of_isColimit_cofan`: the statement above.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0F15
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- If a coproduct of algebraic spaces, formed among the fppf sheaves of sets, is an algebraic
space, the inclusions of the summands are an étale covering of it. -/
theorem isEtaleCovering_of_isColimit_cofan {I : Type u}
    {A : I → Sheaf (BigFppfOver.topology B S hS) (Type u)}
    {X : Sheaf (BigFppfOver.topology B S hS) (Type u)}
    (hA : ∀ i, IsAlgebraicSpace B S hS (A i).obj) (hX : IsAlgebraicSpace B S hS X.obj)
    (ι : ∀ i, A i ⟶ X) (hc : IsColimit (Cofan.mk X ι)) :
    Space.IsEtaleCovering B S hS (fun i ↦ (A i).obj) (fun i ↦ (ι i).hom) := by
  have hι (i : I) : IsOpenImmersion B S hS (ι i).hom := coproductIncl_isOpenImmersion B S hS A X ι
    hc i
  let O (i : I) : Subfunctor X.obj := Subfunctor.range (ι i).hom
  have hO (i : I) : IsOpenSubspace B S hS (O i) :=
    isOpenSubspace_subfunctorRange B S hS (hA i) (hι i)
  let k : (∐ fun i ↦ (A i).obj) ⟶ (∐ fun i ↦ (O i).toFunctor) :=
    Sigma.desc fun i ↦ Subfunctor.toRange (ι i).hom ≫ Sigma.ι (fun i ↦ (O i).toFunctor) i
  have hk : k ≫ Sigma.desc (fun i ↦ (O i).ι) = Sigma.desc (fun i ↦ (ι i).hom) :=
    Sigma.hom_ext _ _ fun i ↦ by simp [k, O, Subfunctor.toRange_ι]
  have := coproduct_locallySurjective (BigFppfOver.topology B S hS) A ι hc
  have hcov : IsZariskiCover B S hS I O :=
    ⟨hO, Presheaf.isLocallySurjective_of_isLocallySurjective_fac _ hk⟩
  have hp := (isZariskiCover_iff_iUnion_points B S hS X.obj hX I O hO).1 hcov
  have (i : I) : Mono (ι i).hom := mono_of_isOpenImmersion B S hS _ (hι i)
  refine ⟨hX, hA, fun i ↦ isEtale_of_isOpenImmersion B S hS (hι i), ?_⟩
  simpa only [O, range_pointsMap_ι_range] using hp

end AlgebraicGeometry.Space

end
