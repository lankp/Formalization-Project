/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/GeometricallyIrreducibleFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import SchemeTheory.Descent.Etale.FpqcDescentApplication.OpenImmersion
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap

/-!
# An étale separated morphism with geometrically irreducible fibres is an isomorphism

A morphism which is étale and separated and all of whose fibres are geometrically irreducible is
an isomorphism. Over a field the statement is the structure theory of étale algebras: an étale
scheme over `κ` is a disjoint union of spectra of finite separable extensions, and geometric
irreducibility cuts that down to `Spec κ` itself. The proof given here avoids the structure
theory: a separated étale morphism has a diagonal which is both an open and a closed immersion,
so over an irreducible base its range is a nonempty clopen subset of the irreducible scheme
`X ×_S X` and therefore everything; hence the morphism is a monomorphism, and a flat
monomorphism locally of finite presentation is an open immersion, which together with the
surjectivity that geometric irreducibility already provides makes it an isomorphism.

The general case follows fibre by fibre: each fibre is an isomorphism onto the spectrum of the
residue field, which is exactly injectivity on points together with triviality of the residue
field extensions, i.e. universal injectivity by Stacks 01S4. Stacks 02LC then makes the morphism
an open immersion and surjectivity makes it an isomorphism.

This is the input to the base case `n = 0` of the induction in the first proof of Stacks 05I5:
there `X ⟶ S` is smooth of relative dimension `0` — equivalently étale — between affine schemes,
with geometrically integral fibres, and the source concludes `X = S` from Stacks 02LC and the
closed point of the local scheme `S` being in the image. The statement below is stronger: no
locality of the base is needed, because geometric irreducibility of *every* fibre already forces
surjectivity.

## Main results

* `AlgebraicGeometry.isIso_residueFieldMap_of_isIso_fiberToSpecResidueField`: a morphism whose
  fibre through a point is the spectrum of the residue field of the image induces an isomorphism
  on the residue field at that point. This step needs no hypothesis on the morphism.

## Implementation notes

The hypothesis is `AlgebraicGeometry.GeometricallyIrreducible` rather than
`AlgebraicGeometry.GeometricallyIntegral`: an étale scheme over a field is automatically reduced,
so the reducedness half of integrality is not used. The weaker hypothesis is also the one that is
cheapest to supply, since `GeometricallyIntegral` implies it by instance.

Separatedness cannot be dropped: the affine line with a doubled origin is étale over the affine
line with irreducible — indeed one- or two-point — fibres and is not a monomorphism. In the
application the morphism is affine, hence separated.

## References

* [Stacks Project, Tag 02LC](https://stacks.math.columbia.edu/tag/02LC)
* [Stacks Project, Tag 01S4](https://stacks.math.columbia.edu/tag/01S4)
* [Stacks Project, Tag 05I5](https://stacks.math.columbia.edu/tag/05I5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- If the fibre of `f` through `x` is the spectrum of the residue field of `f x`, then `f`
induces an isomorphism on the residue field at `x`. The square of
`AlgebraicGeometry.Scheme.Hom.fiber_fac` expresses the composite `κ(f x) ⟶ κ(x) ⟶ κ(w)`, for `w`
the point of the fibre over `x`, as a composite of two residue field maps which are isomorphisms
— the one of `Spec κ(f x) ⟶ S`, a preimmersion, and the one of the fibre morphism — and the
second factor `κ(x) ⟶ κ(w)` is an isomorphism because `f.fiberι` is a preimmersion. -/
theorem isIso_residueFieldMap_of_isIso_fiberToSpecResidueField (f : X ⟶ S) (x : X)
    [IsIso (f.fiberToSpecResidueField (f x))] : IsIso (f.residueFieldMap x) := by
  have h₁ : IsIso ((f.fiberι (f x)).residueFieldMap (f.asFiber x)) :=
    isIso_residueFieldMap_of_isPreimmersion _ _
  have h₂ : IsIso ((S.fromSpecResidueField (f x)).residueFieldMap
      (f.fiberToSpecResidueField (f x) (f.asFiber x))) :=
    isIso_residueFieldMap_of_isPreimmersion _ _
  have hRHS : IsIso ((f.fiberToSpecResidueField (f x) ≫
      S.fromSpecResidueField (f x)).residueFieldMap (f.asFiber x)) := by
    rw [Scheme.residueFieldMap_comp]
    exact IsIso.comp_isIso' h₂ inferInstance
  rw [← Scheme.Hom.fiber_fac f (f x), Scheme.residueFieldMap_comp] at hRHS
  have hfin : IsIso (f.residueFieldMap (f.fiberι (f x) (f.asFiber x))) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ _ ((f.fiberι (f x)).residueFieldMap (f.asFiber x))
      h₁ hRHS
  rwa [Scheme.Hom.fiberι_asFiber] at hfin

end AlgebraicGeometry

end
