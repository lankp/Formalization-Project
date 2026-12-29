/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/TripleComparisonSectionRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.GluedRepresents
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.TripleComparison

/-!
# The quadruple-to-triple map is a map out of the graded ring `A = Γ(S, 𝒜)`

In Situation 01NN the homogeneous sections of `𝒜` over an open `U ⊆ S` form a graded
commutative ring, `DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra.sectionRing`,
whose degree-`n` piece is `Γ(U, 𝒜_n)`; for `U = S` this is the graded ring `A = Γ(S, 𝒜)` that
Tag 01NU's proof forms `Proj(A)` from, and the source's map out of the Veronese subring
`A^{(d)}` has the pieces `A_{kd} = Γ(S, 𝒜_{kd})` as its sources.

`DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.globalSectionHom`, built in
`SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.TripleComparison`, is a map out of
`Γ(S, (situationAlgebra 𝒜)_{kd})`. This file records that its source *is* the degree-`kd` piece
of that graded ring, and that the multiplication its multiplicativity statement uses *is* the
graded multiplication of that ring — both on the nose, with no comparison map. So the family of
maps of `TripleComparison` is literally a homomorphism of graded rings out of the Veronese
regrading `A^{(d)}`, which is the `ψ` of a triple of Section 01N4 except for its target.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.sectionRingHom`: the degree-`k` component
  retyped as a map out of `A_{kd}`.

## What is still missing for a triple of Section 01N4

The *target*. A triple's `ψ` lands in `Γ_*(T, L) = ⨁_{n ≥ 0} Γ(T, L^{⊗ n})` as the library
spells it, `DCAG.AlgebraicGeometry.ProjTriple.gammaStar`, whose degree-`n` summand is the
sections of `DCAG.SheafOfModules.TensorPower.tensorPower` over the *terminal* open
`⊤_ (Opens T)` rather than over `⊤`, and whose multiplication is
`DCAG.SheafOfModules.sectionRingMul`. The maps here land in the sections over `⊤` of
`(laurent L).piece k`, which is the same tensor power by `rfl`
(`DCAG.SheafOfModules.TensorPower.laurentAlgebra_piece`), and their multiplicativity is
stated for the Laurent multiplication `DCAG.SheafOfModules.TensorPower.mulBilinear`. Two
comparisons therefore remain: the restriction `⊤_ (Opens T) ⟶ ⊤` of
`DCAG.AlgebraicGeometry.ProjTriple.toTopSection`, and the agreement of `mulBilinear` with
`sectionRingMul`. Neither is carried out here, and neither is the converse direction of Tag
01NU; see the "What this is and is not" section of
`SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.TripleComparison`.

## References

* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Section 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry DCAG.RingedSpace
open DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {T S : Scheme.{u}} {f : T ⟶ S} {B : SheafGradedAlgebra S} {d : ℕ}
  {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- **The degree-`k` component of the map `A^{(d)} ⟶ Γ_*(T, L)` of Section 01N4**, retyped as a
map out of `A_{kd} = Γ(S, 𝒜_{kd})`, the degree-`k` piece of the Veronese regrading of the graded
ring of Situation 01NN. This is
`DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.globalSectionHom` with its source read
through `sectionPieces_eq_globalSectionHom_domain`. -/
def sectionRingHom (ψ : Twisting f (situationAlgebra B) (d : ℤ) L) (k : ℕ) :
    B.sectionPieces ⊤ (k * d) →+
      ((laurent L).piece (k : ℤ)).val.obj (op (⊤ : Opens T.toRingedSpace.carrier)) :=
  ψ.globalSectionHom (k : ℤ)

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
