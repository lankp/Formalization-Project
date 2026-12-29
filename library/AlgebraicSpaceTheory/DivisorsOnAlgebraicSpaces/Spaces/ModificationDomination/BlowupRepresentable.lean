/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModificationDomination/BlowupRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModificationDomination.AffineCentre
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupAffineChartReesUnconditional
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupExistence
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowupDominating
public import SchemeTheory.Divisors.Size.Blowup

/-!
# The blowup of an affine scheme is the blowup of the algebraic space it represents

Let `T` be an object of the big fppf site over `S` whose underlying scheme is affine and let `K`
be a quasi-coherent sheaf of ideals on it. The blowup `blowUp K ⟶ T` of the scheme, regarded as a
morphism of algebraic spaces, is the blowup of the algebraic space represented by `T` along the
closed subspace `Z_K` cut out by `K`, when `V(K) ⟶ T` is of finite presentation: it is a final
object of the category of Stacks 085U.

## Main definitions

* `AlgebraicGeometry.Space.blowUpObj`, `AlgebraicGeometry.Space.blowUpObjHom`: the scheme blowup
  `blowUp K ⟶ T` as a morphism of the site.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The blowup `blowUp K` of the scheme underlying a site object `T` in a sheaf of ideals `K`, as
an object of the site over `S`. -/
def blowUpObj (T : BigFppfOver B S hS)
    (K : ((BigFppfOver.toScheme B S hS).obj T).IdealSheafData) : BigFppfOver B S hS :=
  BigFppfOver.mk B S hS (lt_of_le_of_lt (Scheme.size_blowUp_le K) T.left.property)
    (_root_.AlgebraicGeometry.blowUpToBase K ≫ B.inclusion.map T.hom)

/-- The blowup morphism `blowUp K ⟶ T`, as a morphism of the site. -/
def blowUpObjHom (T : BigFppfOver B S hS)
    (K : ((BigFppfOver.toScheme B S hS).obj T).IdealSheafData) : blowUpObj T K ⟶ T :=
  Over.homMk (ObjectProperty.homMk (_root_.AlgebraicGeometry.blowUpToBase K)) rfl

end AlgebraicGeometry.Space

end
