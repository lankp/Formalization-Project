/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/CoproductZariskiCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Size.BigFppfSite
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.OpenSubobject
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.CoproductSummands
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationArrowIso
public import SchemeTheory.TopologiesOnSchemes.Fppf.Sheafification

/-!
# The Zariski covering of a coproduct by its summands

## Main results

* `AlgebraicGeometry.Space.isZariskiCover_range_cofan_inj`: the summands of a coproduct of algebraic
  spaces form a Zariski covering of it.

## References

* [Stacks Project, Tag 02YY](https://stacks.math.columbia.edu/tag/02YY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

section Cofan

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {I : Type u} {F : I → Sheaf (BigFppfOver.topology B S hS) (Type u)}
  {P : Sheaf (BigFppfOver.topology B S hS) (Type u)}

/-- The images of the summands of a coproduct of algebraic spaces form a Zariski covering of it. -/
theorem isZariskiCover_range_cofan_inj (ι : ∀ i, F i ⟶ P) (hP : IsColimit (Cofan.mk P ι))
    (hF : ∀ i, IsAlgebraicSpace B S hS (F i).obj) :
    IsZariskiCover B S hS I fun i ↦ Subfunctor.range (ι i).hom :=
  ⟨fun i ↦ isOpenSubspace_range_cofan_inj ι hP i (hF i),
    CategoryTheory.Sheaf.isLocallySurjective_sigmaDesc_of_range_le _ ι hP
      (fun i ↦ (Subfunctor.range (ι i).hom).ι) fun i ↦ by rw [Subfunctor.range_ι]⟩

end Cofan

end AlgebraicGeometry.Space

end
