/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjInvertibleMorphism/ClauseTwoRepresenting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.RelativeProjRepresents

/-!
# The morphism to the relative `Proj` given by a class of quadruples

Let `𝒜` be a quasi-coherent graded algebra on a scheme `S`. An element of `F(W)` gives a morphism
from `W` to the relative `Proj` of `𝒜`. For the class of a quadruple of degree `k` it is the
composite of the morphism to the open `U_k` with the inclusion.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjInvertibleMorphism.F.toLim`: an element of `F(W)` as an
  element of the functor extended from quasi-compact schemes.
* `DCAG.AlgebraicGeometry.RelativeProjInvertibleMorphism.F.classifyingMorphism`: the morphism given
  by an element of `F(W)`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjInvertibleMorphism.F.classifyingMorphism_mk`: the morphism
  given by the class of a quadruple.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.canonicalIso_relativeProj`: the canonical
  isomorphism of the relative `Proj` with itself.

## References

* [Stacks Project, Tag 01NX](https://stacks.math.columbia.edu/tag/01NX)
* [Stacks Project, Tag 01NZ](https://stacks.math.columbia.edu/tag/01NZ)
* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open DCAG.RingedSpace
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

/-- The canonical isomorphism of the relative `Proj` with itself is the identity. -/
theorem canonicalIso_relativeProj {S : Scheme.{u}} (A : SheafGradedAlgebra S) :
    canonicalIso A (relativeProj A) = Iso.refl _ :=
  (existsUnique_isoOver A (relativeProj A)).unique
    ⟨fun U ↦ chart_comp_canonicalIso_hom A (relativeProj A) U,
      canonicalIso_hom_comp_toBase A (relativeProj A)⟩
    ⟨fun _ ↦ Category.comp_id _, Category.id_comp _⟩

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

namespace DCAG.AlgebraicGeometry.RelativeProjInvertibleMorphism

variable {S W : Scheme.{u}} (A : SheafGradedAlgebra.{u} S)

/-- The element of the functor extended from quasi-compact schemes given by an element `ξ` of
`F(W)`. Its value at a morphism `g : W' ⟶ W` with `W'` quasi-compact is `g^*ξ`. -/
def F.toLim (ξ : F (situationAlgebra A) W) : (F.limFunctor (situationAlgebra A)).obj (op W) where
  val _ _ g := F.pullback g ξ
  compat _ _ _ _ h g := (F.pullback_comp g h ξ).symm

/-- The morphism from `W` to the relative `Proj` given by an element of `F(W)`. -/
def F.classifyingMorphism (ξ : F (situationAlgebra A) W) : W ⟶ (relativeProj A).scheme :=
  (relativeProjRepresentableByFunctor A).homEquiv.symm (F.toLim A ξ)

/-- The morphism given by the class of a quadruple of degree `k ≥ 1` is the composite of the
morphism `W ⟶ U_k` given by its class in `F_k(W)` with the inclusion, up to the canonical
isomorphism of the relative `Proj` with itself. -/
theorem F.classifyingMorphism_mk {g : W ⟶ S} {k : ℕ} (hk : 0 < k)
    (Q : Quadruple g (situationAlgebra A) (k : ℤ)) :
    F.classifyingMorphism A (F.mk g (by exact_mod_cast hk) Q)
      = Fd.homDegreeOpen A (relativeProj A) hk (Fd.mk g Q)
          ≫ ((relativeProj A).degreeOpen k).ι ≫ (canonicalIso A (relativeProj A)).inv := by
  change (F.representableByRelativeProjOfCharts A (relativeProj A)).homEquiv.symm
        (F.toLim A (F.mk g (by exact_mod_cast hk) Q)) ≫ (canonicalIso A (relativeProj A)).inv = _
  rw [← Category.assoc]
  congr 1
  refine (Scheme.QcClassifying.eq_toHom _ _ _ fun V hV ↦ ?_).symm
  change V.ι ≫ Fd.homDegreeOpen A (relativeProj A) hk (Fd.mk g Q) ≫ _
      = Fd.homDegreeOpen A (relativeProj A) hk (Fd.pullback V.ι (Fd.mk g Q)) ≫ _
  rw [Fd.homDegreeOpen_pullback']
  exact (Category.assoc _ _ _).symm

end DCAG.AlgebraicGeometry.RelativeProjInvertibleMorphism

end
