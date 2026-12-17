import FourierMukai.Scheme.Affine
import FourierMukai.Scheme.SpaltensteinReplacement

/-!
# Spaltenstein replacement data for modules over a ring

`AffineSpaltensteinInput A` is the K-projective replacement data of
`DerivedCoproducts.KProjectiveReplacementData` for complexes of `A`-modules, at Mathlib's standard
model of `D(A-Mod)`; `Spaltenstein.affineSpaltensteinInput` constructs it.
-/

@[expose] public section

namespace RelativeFM

open CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

attribute [local instance] HasDerivedCategory.standard

/-- Spaltenstein's unbounded K-projective replacement theorem for complexes of
`A`-modules, with its proof data exposed. -/
abbrev AffineSpaltensteinInput (A : Type u) [CommRing A] :=
  @DerivedCoproducts.KProjectiveReplacementData (ModuleCat.{u} A) _ _
    (HasDerivedCategory.standard _)

end

end RelativeFM
