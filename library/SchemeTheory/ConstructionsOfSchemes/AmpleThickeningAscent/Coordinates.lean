/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleThickeningAscent/Coordinates.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleTheory.Basic
public import SchemeTheory.Divisors.NonvanishingLocusRestrict
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.Basic
public import SchemeTheory.Divisors.SectionPowerOpen
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.Nonvanishing

/-!
# Local coordinates of sections of the powers of an invertible module

Let `M` be an `𝒪_X`-module with sectionwise trivializations `τ i` over a family of opens `U i`,
with basis sections `b i`. On an overlap the basis sections differ by the *transition functions*
`w i j`, defined by `b j = w i j • b i` on `U i ⊓ U j`; they satisfy the cocycle rule
`w i l = w i j * w j l` on triple overlaps.

The powers `b i ^ (m + 1)` (`DCAG.TensorSectionPower.secPow`) are bases of `M ^ (m + 1)`, with
transition functions `w i j ^ (m + 1)`. A family of functions `f i` on the `U i` transforming by
`f i = w i j ^ (m + 1) * f j` is therefore the family of coordinates of exactly one global section
of `M ^ (m + 1)`, whose nonvanishing locus meets `U i` in the basic open of `f i`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.NonvanishingLocusRestrict (nonvanishingLocusOn mem_nonvanishingLocusOn_iff
  nonvanishingLocusOn_top)
open DCAG.TensorSectionPower (powObj secPow)
open DCAG.NonvanishingOpen (basis triv)
open DCAG.AmpleLocallyClosed (pullbackModule)

universe u

namespace DCAG.AmpleThickeningAscent

variable {X : Scheme.{u}}

/-! ### Transition functions -/

variable (M : X.Modules) {ι : Type*} {U : ι → X.Opens}
  (τ : ∀ i, DCAG.SheafDescent.Trivialization X.presheaf M.val (U i))

/-! ### Coordinates of a section of a power of a pulled-back module -/

section Pullback

variable {Y : Scheme.{u}} (k : Y ⟶ X) [DCAG.Ample.IsInvertibleModule X M]

local notation "L" => pullbackModule k M

end Pullback

end DCAG.AmpleThickeningAscent

end
